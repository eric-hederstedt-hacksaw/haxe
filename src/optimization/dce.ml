(*
	The Haxe Compiler
	Copyright (C) 2005-2019  Haxe Foundation

	This program is free software; you can redistribute it and/or
	modify it under the terms of the GNU General Public License
	as published by the Free Software Foundation; either version 2
	of the License, or (at your option) any later version.

	This program is distributed in the hope that it will be useful,
	but WITHOUT ANY WARRANTY; without even the implied warranty of
	MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
	GNU General Public License for more details.

	You should have received a copy of the GNU General Public License
	along with this program; if not, write to the Free Software
	Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA  02110-1301, USA.
 *)

open Ast
open Common
open Type
open Globals

type dce_mode =
	| DceNo
	| DceStd
	| DceFull

type dce = {
	com : context;
	full : bool;
	std_dirs : string list;
	debug : bool;
	follow_expr : texpr -> unit;
	dependent_types : (string list * string,module_type list) Hashtbl.t;
	mutable curclass : tclass;
	mutable added_fields : (tclass * tclass_field * bool) list;
	mutable marked_fields : tclass_field list;
	mutable marked_maybe_fields : tclass_field list;
	marked_constructors : tclass array;
	marked_core_types : metadata array;
	track_tries : bool;
	mutable has_try : bool;
	mutable t_stack : t list ref;
	mutable ts_stack : t list;
	mutable features : (string,(tclass * tclass_field * bool) list) Hashtbl.t;
	feature_lengths_seen : bool array;
}

let push_class dce c =
	let old = dce.curclass in
	dce.curclass <- c;
	(fun () ->
		dce.curclass <- old
	)

(* checking *)

(* check for @:keepSub metadata, which forces @:keep on child classes *)
let rec super_forces_keep c =
	Meta.has Meta.KeepSub c.cl_meta || match c.cl_super with
	| Some (csup,_) -> super_forces_keep csup
	| _ -> false

let overrides_extern_field cf c =
	let is_extern c cf = (has_class_flag c CExtern) && cf.cf_expr = None in
	let rec loop c cf =
		match c.cl_super with
		| None -> false
		| Some (c,_) ->
			try
				let cf = PMap.find cf.cf_name c.cl_fields in
				if is_extern c cf then
					true
				else
					loop c cf
			with Not_found ->
				false
	in
	loop c cf

let is_std_file dce file =
	List.exists (fun pfx -> ExtString.String.starts_with file ~prefix:pfx) dce.std_dirs

let keep_metas = [Meta.Keep;Meta.Expose]

(* check if a class is kept entirely *)
let keep_whole_class dce c =
	Meta.has_one_of keep_metas c.cl_meta
	|| not (dce.full || is_std_file dce (Path.UniqueKey.lazy_path c.cl_module.m_extra.m_file) || has_meta Meta.Dce c.cl_meta)
	|| super_forces_keep c
	|| (match c with
		| { cl_path = ([],("Math"|"Array"))} when dce.com.platform = Js -> false
		| { cl_path = ["flash";"_Boot"],"RealBoot" } -> true
		| _ when (has_class_flag c CExtern) -> true
		| { cl_path = [],"String" }
		| { cl_path = [],"Array" } -> not (dce.com.platform = Js)
		| _ -> false)

let keep_whole_enum dce en =
	Meta.has_one_of keep_metas en.e_meta
	|| not (dce.full || is_std_file dce (Path.UniqueKey.lazy_path en.e_module.m_extra.m_file) || has_meta Meta.Dce en.e_meta)

let mk_used_meta pos =
	Meta.Used,[],(mk_zero_range_pos pos)

let mk_keep_meta pos =
	Meta.Keep,[],(mk_zero_range_pos pos)

(*
	Check if a field is kept.
	`keep_field` is checked to determine the DCE entry points, i.e. all fields that have `@:keep` or kept for other reasons.
	And then it is used at the end to check which fields can be filtered from their classes.
*)
let rec keep_field dce cf c is_static =
	Meta.has_one_of (Meta.Used :: keep_metas) cf.cf_meta
	|| cf.cf_name = "__init__"
	|| has_class_field_flag cf CfExtern
	|| (not is_static && overrides_extern_field cf c)
	|| (
		cf.cf_name = "new"
		&& match c.cl_super with (* parent class kept constructor *)
			| Some ({ cl_constructor = Some ctor } as csup, _) -> keep_field dce ctor csup false
			| _ -> false
	)
	|| begin
		let check_accessor prefix =
			try
				let fields = if is_static then c.cl_statics else c.cl_fields in
				let accessor = PMap.find (prefix ^ cf.cf_name) fields in
				keep_field dce accessor c is_static
			with Not_found -> false
		in
		match cf.cf_kind with
		| Var { v_read = AccCall } -> check_accessor "get_"
		| Var { v_write = AccCall } -> check_accessor "set_"
		| _ -> false
	end

(* marking *)

(* A physical instance field keeps the entire constructor chain. Remember
   completed walks for this DCE run only; classes may share a module. *)
let constructor_slot dce c = c.cl_module.m_id land (Array.length dce.marked_constructors - 1)

(* Feature registrations are complete before marking. Removals can
   only leave false positives. Check lengths, not cached name contents,
   and leave oversize concatenations to the original string operations. *)
let rec possible_feature dce n = function
	| _ when n > Sys.max_string_length -> true
	| [] -> dce.feature_lengths_seen.(n land 255)
	| part :: rest -> possible_feature dce (n + String.length part + 1) rest

let rec check_feature dce s =
	if dce.feature_lengths_seen.((String.length s) land 255) then
		lookup_feature dce s

and lookup_feature dce s =
	match Hashtbl.find_opt dce.features s with
	| None -> ()
	| Some l ->
		try
			List.iter (fun (c,cf,stat) ->
				mark_field dce c cf stat
			) l;
			Hashtbl.remove dce.features s;
		with Not_found ->
			()

and check_field_feature dce ((pack,cl) as path) name =
	if possible_feature dce (String.length cl + 1 + String.length name) pack then
		lookup_feature dce (s_type_path path ^ "." ^ name)

and check_wildcard dce ((pack,cl) as path) =
	if possible_feature dce (String.length cl + 2) pack then
		lookup_feature dce (Printf.sprintf "%s.*" (s_type_path path))

and check_and_add_feature dce s =
	check_feature dce s;
	assert (dce.curclass != null_class);
	Hashtbl.replace dce.curclass.cl_module.m_extra.m_features s true

and add_field dce c cf stat =
	if not (Meta.has Meta.Used cf.cf_meta) then begin
		cf.cf_meta <- (mk_used_meta cf.cf_pos) :: cf.cf_meta;
		dce.added_fields <- (c,cf,stat) :: dce.added_fields;
		dce.marked_fields <- cf :: dce.marked_fields;
		check_field_feature dce c.cl_path cf.cf_name
	end

(* mark a field as kept *)
and mark_field dce c cf stat =
	if cf.cf_name = "new" then begin
		let slot = constructor_slot dce c in
		if dce.marked_constructors.(slot) != c then begin
			let rec loop cl =
				begin match cl.cl_constructor with
				| Some cf -> add_field dce c cf stat
				| None -> ()
				end;
				match cl.cl_super with
				| Some(csup,_) -> loop csup
				| None -> ()
			in
			loop c;
			dce.marked_constructors.(slot) <- c
		end
	end else if (stat || dce.marked_constructors.(constructor_slot dce c) == c) && Meta.has Meta.Used cf.cf_meta then
		()
	else begin
		begin match c.cl_super with
		| Some (csup,_) when not (PMap.mem cf.cf_name (if stat then c.cl_statics else c.cl_fields)) ->
			mark_field dce csup cf stat
		| _ ->
			add_field dce c cf stat
		end;
		if not stat && is_physical_field cf then
			match c.cl_constructor with
				| None -> ()
				| Some ctor -> mark_field dce c ctor false
	end

let rec update_marked_class_fields dce c =
	let pop = push_class dce c in
	(* mark all :?used fields as surely :used now *)
	List.iter (fun cf ->
		if Meta.has Meta.MaybeUsed cf.cf_meta then mark_field dce c cf true
	) c.cl_ordered_statics;
	List.iter (fun cf ->
		if Meta.has Meta.MaybeUsed cf.cf_meta then mark_field dce c cf false
	) c.cl_ordered_fields;
	(* we always have to keep super classes and implemented interfaces *)
	(match c.cl_init with None -> () | Some init -> dce.follow_expr init);
	List.iter (fun (c,_) -> mark_class dce c) c.cl_implements;
	(match c.cl_super with None -> () | Some (csup,pl) -> mark_class dce csup);
	pop()

(* mark a class as kept. If the class has fields marked as @:?keep, make sure to keep them *)
and mark_class dce c = if not (Meta.has Meta.Used c.cl_meta) then begin
	c.cl_meta <- (mk_used_meta c.cl_pos) :: c.cl_meta;
	check_wildcard dce c.cl_path;
	update_marked_class_fields dce c;
end

let rec on_stack t = function
	| [] -> false
	| t' :: rest -> Type.fast_eq t t' || on_stack t rest

let rec mark_enum dce e = if not (Meta.has Meta.Used e.e_meta) then begin
	e.e_meta <- (mk_used_meta e.e_pos) :: e.e_meta;
	check_and_add_feature dce "has_enum";
	check_wildcard dce e.e_path;
	PMap.iter (fun _ ef -> mark_t dce ef.ef_pos ef.ef_type) e.e_constrs;
end

and mark_abstract dce a = if not (Meta.has Meta.Used a.a_meta) then begin
	check_wildcard dce a.a_path;
	a.a_meta <- (mk_used_meta a.a_pos) :: a.a_meta
end

(* Core types occur throughout expression trees. A cached metadata list
   certifies all three flags; replacing the list invalidates the hit. *)
and mark_core_type dce a =
	let meta = a.a_meta in
	let slot = a.a_pos.pmin land (Array.length dce.marked_core_types - 1) in
	if meta != [] && dce.marked_core_types.(slot) == meta then
		true
	else if Meta.has Meta.CoreType meta && not (Meta.has Meta.MultiType meta) then begin
		mark_abstract dce a;
		dce.marked_core_types.(slot) <- a.a_meta;
		true
	end else
		false

and mark_params dce p = function
	| [] -> ()
	| t :: tl ->
		mark_t dce p t;
		mark_params dce p tl

and mark_args dce p = function
	| [] -> ()
	| (_,_,t) :: tl ->
		mark_t dce p t;
		mark_args dce p tl

(* No stack search or push for types with nothing left to mark. *)
and mark_t dce p t =
	let stack = dce.t_stack in
	(* Look through resolved wrappers for the leaf checks, but keep the
	   original type on the stack when descending into other types. *)
	let leaf = match t with
		| TMono {tm_type = Some t} | TLazy {contents = LAvailable t} when !stack = [] -> t
		| _ -> t
	in
	match leaf with
	| TDynamic _ | TAnon _ | TMono {tm_type = None} -> ()
	| TInst(c,[]) when Meta.has Meta.Used c.cl_meta -> ()
	| TEnum(e,[]) when Meta.has Meta.Used e.e_meta -> ()
	| TAbstract(a,[]) when mark_core_type dce a -> ()
	| _ when on_stack t !stack -> ()
	| _ ->
		stack := t :: !stack;
		begin match follow t with
		| TInst({cl_kind = KTypeParameter tl} as c,pl) ->
			if not (Meta.has Meta.Used c.cl_meta) then begin
				c.cl_meta <- (mk_used_meta c.cl_pos) :: c.cl_meta;
				mark_params dce p tl;
			end;
			mark_params dce p pl
		| TInst(c,pl) ->
			mark_class dce c;
			mark_params dce p pl
		| TFun(args,ret) ->
			mark_args dce p args;
			mark_t dce p ret
		| TEnum(e,pl) ->
			mark_enum dce e;
			mark_params dce p pl
		| TAbstract(a,pl) when Meta.has Meta.MultiType a.a_meta ->
			begin try
				mark_t dce p (snd (AbstractCast.find_multitype_specialization dce.com a pl p))
			with Error.Error _ ->
				()
			end
		| TAbstract(a,pl) ->
			mark_abstract dce a;
			mark_params dce p pl;
			if not (Meta.has Meta.CoreType a.a_meta) then
				mark_t dce p (Abstract.get_underlying_type a pl)
		| TLazy _ | TDynamic _ | TType _ | TAnon _ | TMono _ -> ()
		end;
		stack := List.tl !stack

let mark_mt dce mt = match mt with
	| TClassDecl c ->
		mark_class dce c;
	| TEnumDecl e ->
		mark_enum dce e
	| TAbstractDecl a ->
		(* abstract 'feature' is defined as the abstract type beeing used as a value, not as a type *)
		if not (Meta.has Meta.ValueUsed a.a_meta) then a.a_meta <- (Meta.ValueUsed,[],a.a_pos) :: a.a_meta;
		mark_abstract dce a
	| TTypeDecl _ ->
		()

(* find all dependent fields by checking implementing/subclassing types *)
let rec mark_dependent_fields dce csup n stat =
	let rec loop c =
		(try
			let cf = PMap.find n (if stat then c.cl_statics else c.cl_fields) in
			(* if it's clear that the class is kept, the field has to be kept as well. This is also true for
				extern interfaces because we cannot remove fields from them *)
			if Meta.has Meta.Used c.cl_meta || ((has_class_flag csup CInterface) && (has_class_flag csup CExtern)) then mark_field dce c cf stat
			(* otherwise it might be kept if the class is kept later, so mark it as :?used *)
			else if not (Meta.has Meta.MaybeUsed cf.cf_meta) then begin
				cf.cf_meta <- (Meta.MaybeUsed,[],cf.cf_pos) :: cf.cf_meta;
				dce.marked_maybe_fields <- cf :: dce.marked_maybe_fields;
			end
		with Not_found ->
			(* if the field is not present on current class, it might come from a base class *)
			(match c.cl_super with None -> () | Some (csup,_) -> loop csup))
	in
	let rec loop_inheritance c =
		loop c;
		List.iter (fun d -> loop_inheritance d) c.cl_descendants;
	in
	loop_inheritance csup

(* expr and field evaluation *)

let opt f e = match e with None -> () | Some e -> f e

let rec to_string dce t = match t with
	| TInst(c,tl) ->
		field dce c "toString" false;
	| TType(tt,tl) ->
		if not (on_stack t dce.ts_stack) then begin
			dce.ts_stack <- t :: dce.ts_stack;
			to_string dce (apply_typedef tt tl)
		end
	| TAbstract({a_impl = Some c} as a,tl) ->
		if Meta.has Meta.CoreType a.a_meta then
			field dce c "toString" false
		else
			to_string dce (Abstract.get_underlying_type a tl)
	| TMono r ->
		(match r.tm_type with
		| Some t -> to_string dce t
		| _ -> ())
	| TLazy f ->
		to_string dce (lazy_type f)
	| TDynamic (Some t) ->
		to_string dce t
	| TEnum _ | TFun _ | TAnon _ | TAbstract({a_impl = None},_) | TDynamic None ->
		(* if we to_string these it does not imply that we need all its sub-types *)
		()

and field dce c n stat =
	let find_field n =
		if n = "new" then match c.cl_constructor with
			| None -> raise Not_found
			| Some cf -> cf
		else PMap.find n (if stat then c.cl_statics else c.cl_fields)
	in
	(try
		let cf = find_field n in
		mark_field dce c cf stat;
	with Not_found -> try
		if (has_class_flag c CInterface) then begin
			let rec loop cl = match cl with
				| [] -> raise Not_found
				| (c,_) :: cl ->
					try field dce c n stat with Not_found -> loop cl
			in
			loop c.cl_implements
		end else match c.cl_super with Some (csup,_) -> field dce csup n stat | None -> raise Not_found
	with Not_found -> try
		match c.cl_kind with
		| KTypeParameter tl ->
			let rec loop tl = match tl with
				| [] -> raise Not_found
				| TInst(c,_) :: cl ->
					(try field dce c n stat with Not_found -> loop cl)
				| t :: tl ->
					loop tl
			in
			loop tl
		| _ -> raise Not_found
	with Not_found ->
		if dce.debug then prerr_endline ("[DCE] Field " ^ n ^ " not found on " ^ (s_type_path c.cl_path)) else ())

and mark_directly_used_class dce c =
	(* don't add @:directlyUsed if it's used within the class itself. this can happen with extern inline methods *)
	if c != dce.curclass && not (Meta.has Meta.DirectlyUsed c.cl_meta) then
		c.cl_meta <- (Meta.DirectlyUsed,[],c.cl_pos) :: c.cl_meta

and mark_directly_used_enum e =
	if not (Meta.has Meta.DirectlyUsed e.e_meta) then
		e.e_meta <- (Meta.DirectlyUsed,[],e.e_pos) :: e.e_meta

and mark_directly_used_mt dce mt =
	match mt with
	| TClassDecl c ->
		mark_directly_used_class dce c
	| TEnumDecl e ->
		mark_directly_used_enum e
	| _ ->
		()

and mark_directly_used_t dce p t =
	match follow t with
	| TInst({cl_kind = KNormal} as c,pl) ->
		mark_directly_used_class dce c;
		List.iter (mark_directly_used_t dce p) pl
	| TEnum(e,pl) ->
		mark_directly_used_enum e;
		List.iter (mark_directly_used_t dce p) pl
	| TAbstract(a,pl) when Meta.has Meta.MultiType a.a_meta ->
		begin try (* this is copy-pasted from mark_t *)
			mark_directly_used_t dce p (snd (AbstractCast.find_multitype_specialization dce.com a pl p))
		with Error.Error _ ->
			()
		end
	| TAbstract(a,pl) ->
		List.iter (mark_directly_used_t dce p) pl;
		if not (Meta.has Meta.CoreType a.a_meta) then
			mark_directly_used_t dce p (Abstract.get_underlying_type a pl)
	| _ ->
		()

and check_dynamic_write dce fa =
	let n = field_name fa in
	check_and_add_feature dce ("dynamic_write");
	check_and_add_feature dce ("dynamic_write." ^ n)

and check_anon_optional_write dce fa =
	let n = field_name fa in
	check_and_add_feature dce ("anon_optional_write");
	check_and_add_feature dce ("anon_optional_write." ^ n)

and check_anon_write dce fa =
	let n = field_name fa in
	check_and_add_feature dce ("anon_write");
	check_and_add_feature dce ("anon_write." ^ n)

and is_array t = match follow t with
	| TAbstract(a,tl) when not (Meta.has Meta.CoreType a.a_meta) -> is_array (Abstract.get_underlying_type a tl)
	| TInst({ cl_path = ([], "Array")},_) -> true
	| _ -> false

and is_dynamic t = match follow t with
	| TAbstract(a,tl) when not (Meta.has Meta.CoreType a.a_meta) -> is_dynamic (Abstract.get_underlying_type a tl)
	| TDynamic _ -> true
	| _ -> false

and is_string t = match follow t with
	| TAbstract(a,tl) when not (Meta.has Meta.CoreType a.a_meta) -> is_string (Abstract.get_underlying_type a tl)
	| TInst( { cl_path = ([], "String")}, _) -> true
	| _ -> false

and is_const_string e = match e.eexpr with
	| TConst(TString(_)) -> true
	| _ -> false

and expr_field dce e fa is_call_expr =
	begin match fa with
	| FStatic(c,cf) ->
		mark_class dce c;
		mark_field dce c cf true
	| FInstance(c,_,cf) ->
		mark_class dce c;
		mark_field dce c cf false
	| _ ->
		check_field_access dce e.etype fa is_call_expr
	end;
	expr dce e

and check_field_access dce t fa is_call_expr =
	(match fa with
	| FClosure(Some(c,_),cf) when not is_call_expr && dce.com.platform = Python ->
		if c.cl_path = ([], "Array") then begin
			check_and_add_feature dce "closure_Array";
			check_and_add_feature dce ("python.internal.ArrayImpl." ^ cf.cf_name);
			check_and_add_feature dce "python.internal.ArrayImpl"
		end else if c.cl_path = ([], "String") then begin
			check_and_add_feature dce "closure_String";
			check_and_add_feature dce ("python.internal.StringImpl." ^ cf.cf_name);
			check_and_add_feature dce "python.internal.StringImpl"
		end
	| _ -> ());
	let n = field_name fa in
	(match fa with
	| FAnon cf ->
		if Meta.has Meta.Optional cf.cf_meta then begin
			check_and_add_feature dce "anon_optional_read";
			check_and_add_feature dce ("anon_optional_read." ^ n)
		end else begin
			check_and_add_feature dce "anon_read";
			check_and_add_feature dce ("anon_read." ^ n)
		end
	| FDynamic _ ->
		check_and_add_feature dce "dynamic_read";
		check_and_add_feature dce ("dynamic_read." ^ n)
	| FClosure _ ->
		check_and_add_feature dce "closure_read";
		check_and_add_feature dce ("closure_read." ^ n)
	| _ -> ());
	match follow t, fa with
	| TInst(c,_), _
	| _, FClosure (Some (c, _), _) ->
		mark_class dce c;
		field dce c n false
	| TAnon a, _ ->
		(match !(a.a_status) with
		| Statics c ->
			mark_class dce c;
			field dce c n true
		| _ -> ())
	| _ -> ()

and check_op dce op = match op with
	| OpMod ->
		check_and_add_feature dce "binop_%";
	| OpUShr ->
		check_and_add_feature dce "binop_>>>";
	| OpAssignOp op ->
		check_op dce op
	| _ ->
		()

and check_equality dce op t1 t2 =
	if is_dynamic t1 || is_dynamic t2 then
		check_and_add_feature dce (if op = OpEq then "dynamic_binop_==" else "dynamic_binop_!=")
	else if ExtType.is_type_param (follow t1) || ExtType.is_type_param (follow t2) then
		check_and_add_feature dce (if op = OpEq then "type_param_binop_==" else "type_param_binop_!=")

(* Check features before visiting either operand. Addition takes precedence
   over the more general assignment checks, including for array elements. *)
and check_binop dce op e1 e2 = match op,e1.eexpr with
	| (OpAdd | OpAssignOp OpAdd),_ when is_dynamic e1.etype || is_dynamic e2.etype ->
		check_and_add_feature dce "add_dynamic"
	| (OpAdd | OpAssignOp OpAdd),_ when (is_string e1.etype || is_string e2.etype) && not (is_const_string e1 && is_const_string e2) ->
		(match op,e1.eexpr with
		| OpAssignOp _,TArray(e,_) when is_array e.etype -> check_and_add_feature dce "array_write"
		| _ -> ());
		check_and_add_feature dce "unsafe_string_concat"
	| (OpAssign | OpAssignOp _),TArray({etype = TDynamic None},_) ->
		check_op dce op;
		check_and_add_feature dce "dynamic_array_write"
	| (OpAssign | OpAssignOp _),TArray(e,_) when is_array e.etype ->
		check_and_add_feature dce "array_write"
	| (OpAssign | OpAssignOp _),TField(_,(FDynamic _ as fa)) ->
		check_op dce op;
		check_dynamic_write dce fa
	| (OpAssign | OpAssignOp _),TField(_,(FAnon cf as fa)) ->
		check_op dce op;
		if Meta.has Meta.Optional cf.cf_meta then
			check_anon_optional_write dce fa
		else
			check_anon_write dce fa
	| (OpEq | OpNotEq),_ ->
		check_equality dce op e1.etype e2.etype
	| _ ->
		check_op dce op

(* These calls also keep toString methods. Resolve paths and names on every
   visit, before following the callee and its arguments. *)
and check_instance_call dce c pl cf =
	if cf.cf_name = "join" && c.cl_path = ([],"Array") then
		List.iter (to_string dce) pl

and check_static_call dce c cf e2 el = match cf.cf_name,c.cl_path with
	| "trace",(["haxe"],"Log")
	| "string",([],"Std") ->
		mark_class dce c;
		to_string dce e2.etype;
		begin match el with
		| [{eexpr = TObjectDecl fl}] ->
			begin try
				match Expr.field_assoc "customParams" fl with
				| {eexpr = TArrayDecl el} -> List.iter (fun e -> to_string dce e.etype) el
				| _ -> ()
			with Not_found -> ()
			end
		| _ -> ()
		end
	| _ -> ()

and mark_new dce c =
	mark_class dce c;
	mark_directly_used_class dce c;
	field dce c "new" false

and check_array_read dce = function
	| TDynamic None -> check_and_add_feature dce "dynamic_array_read"
	| t -> if is_array t then check_and_add_feature dce "array_read"

and expr dce e =
	mark_t dce e.epos e.etype;
	match e.eexpr with
	| TNew(c,pl,el) ->
		mark_new dce c;
		List.iter dce.follow_expr el;
		mark_params dce e.epos pl;
	| TVar (v,e1) ->
		opt dce.follow_expr e1;
		mark_t dce e.epos v.v_type;
	| TCast(e, Some mt) ->
		check_feature dce "typed_cast";
		mark_mt dce mt;
		mark_directly_used_mt dce mt;
		expr dce e;
	| TObjectDecl(vl) ->
		check_and_add_feature dce "has_anon";
		List.iter (fun (_,e) -> expr dce e) vl;
	| TTypeExpr mt ->
		mark_mt dce mt;
		mark_directly_used_mt dce mt;
	| TTry(e, vl) ->
		dce.has_try <- true;
		expr dce e;
		List.iter (fun (v,e) ->
			if v.v_type != t_dynamic then begin
				check_feature dce "typed_catch";
				mark_directly_used_t dce v.v_pos v.v_type;
			end;
			expr dce e;
			mark_t dce e.epos v.v_type;
		) vl;
	| TCall ({eexpr = TIdent "`trace"},[p;{ eexpr = TObjectDecl(v)}]) ->
		check_and_add_feature dce "has_anon_trace";
		List.iter (fun (_,e) -> expr dce e) v;
		expr dce p;
	| TCall ({eexpr = TIdent "__define_feature__"},[{eexpr = TConst (TString ft)};e]) ->
		Hashtbl.replace dce.curclass.cl_module.m_extra.m_features ft true;
		check_feature dce ft;
		expr dce e;

	| TCall ({eexpr = TConst TSuper} as e,el) ->
		mark_t dce e.epos e.etype;
		List.iter dce.follow_expr el;
	| TUnop((Increment | Decrement),_,({eexpr = TArray _} as e1)) ->
		check_and_add_feature dce "array_write";
		check_and_add_feature dce "array_read";
		expr dce e1;
	| TArray(e1,e2) ->
		check_array_read dce e1.etype;
		expr dce e1;
		expr dce e2;
	| TBinop(op,e1,e2) ->
		check_binop dce op e1 e2;
		expr dce e1;
		expr dce e2;
	| TCall(({ eexpr = TField(ef, fa) } as e2), el ) ->
		(match fa,ef,el with
		| FInstance(c,(_ :: _ as pl),cf),_,_ -> check_instance_call dce c pl cf
		| FStatic(_,cf),{eexpr = TTypeExpr(TClassDecl c)},arg :: args -> check_static_call dce c cf arg args
		| _ -> ());
		mark_t dce e2.epos e2.etype;
		expr_field dce ef fa true;
		List.iter dce.follow_expr el;
	| TField(e,fa) ->
		expr_field dce e fa false;
	| TThrow e ->
		check_and_add_feature dce "has_throw";
		expr dce e;
		let rec loop e =
			to_string dce e.etype;
			Type.iter loop e
		in
		loop e
	| TConst _ | TLocal _ | TIdent _ | TBreak | TContinue -> ()
	| TBlock el ->
		prefetch_block el;
		List.iter dce.follow_expr el
	| _ ->
		Type.iter dce.follow_expr e

(* A restored body has an immutable traversal order. Keep the references,
   not the results of marking: types, metadata and features are still live. *)
let index_expr e =
	let sites = DynArray.create () in
	let add site = DynArray.add sites site in
	let mark e = match e.etype with
		| TDynamic _ | TAnon _ -> ()
		| t -> add (DceType(t,e.epos))
	in
	let access receiver fa is_call = match fa with
		| FInstance(c,_,cf) -> add (DceField(c,cf,false))
		| FStatic(c,cf) -> add (DceField(c,cf,true))
		| _ -> add (DceAccess(receiver.etype,fa,is_call))
	in
	let rec loop e = match e.eexpr with
		| TConst _ | TLocal _ | TIdent _ | TBreak | TContinue ->
			mark e
		| TVar(v,eo) ->
			mark e;
			opt loop eo;
			add (DceVar(v,e.epos))
		| TTypeExpr mt ->
			mark e;
			add (DceModule mt)
		| TNew(c,pl,el) ->
			mark e;
			add (DceNew c);
			List.iter loop el;
			(* Constructor type parameters are marked after the arguments. *)
			List.iter (fun t -> add (DceType(t,e.epos))) pl
		| TArray(e1,e2) ->
			mark e;
			add (DceArrayRead e1.etype);
			loop e1;
			loop e2
		| TField(receiver,fa) ->
			mark e;
			access receiver fa false;
			loop receiver
		| TCall(({eexpr = TField(receiver,fa)} as ef),args) ->
			mark e;
			(match fa,receiver,args with
			| FInstance(c,(_ :: _ as pl),cf),_,_ -> add (DceInstanceCall(c,pl,cf))
			| FStatic(_,cf),{eexpr = TTypeExpr(TClassDecl c)},arg :: rest -> add (DceStaticCall(c,cf,arg,rest))
			| _ -> ());
			mark ef;
			access receiver fa true;
			loop receiver;
			List.iter loop args
		| TBinop(op,e1,e2) ->
			mark e;
			(match op,e1.eexpr with
			| (OpEq | OpNotEq),_ -> add (DceEquality(op,e1.etype,e2.etype))
			(* Two operand types suffice when there is no special write.
			   Keep string literal pairs on the ordinary path. *)
			| OpAdd,_ when not (is_const_string e1 && is_const_string e2) -> add (DceAdd(e1.etype,e2.etype))
			| OpAssignOp OpAdd,_ when
				(match e1.eexpr with TArray _ | TField(_,(FAnon _ | FDynamic _)) -> false | _ -> true) &&
				not (is_const_string e1 && is_const_string e2) -> add (DceAdd(e1.etype,e2.etype))
			(* += can select a feature before the write. For other writes
			   only the receiver type or field access has to stay live. *)
			| OpAssignOp OpAdd,_ -> add (DceBinop(op,e1,e2))
			| (OpAssign | OpAssignOp _),TArray(receiver,_) -> add (DceArrayWrite(receiver.etype,op))
			| (OpAssign | OpAssignOp _),TField(_,(FAnon _ | FDynamic _ as fa)) -> add (DceFieldWrite(fa,op))
			(* Ordinary compound assignments only run check_op. A nested
			   operator must still be inspected recursively. *)
			| (OpAdd | OpMod | OpUShr | OpAssignOp (OpMod | OpUShr | OpAssignOp _)),_ -> add (DceBinop(op,e1,e2))
			| _ -> ());
			loop e1;
			loop e2
		| TUnop((Increment | Decrement),_,{eexpr = TArray _}) ->
			add (DceExpr e)
		| TBlock _ | TFunction _ | TIf _ | TReturn _ | TWhile _ | TFor _ | TSwitch _
		| TMeta _ | TParenthesis _ | TCast(_,None) | TArrayDecl _ | TUnop _
		| TEnumParameter _ | TEnumIndex _ ->
			mark e;
			Type.iter loop e
		| _ ->
			add (DceExpr e)
	in
	loop e;
	DynArray.to_array sites

let mark_site dce = function
	| DceType(t,p) -> mark_t dce p t
	| DceVar(v,p) -> mark_t dce p v.v_type
	| DceModule mt -> mark_mt dce mt; mark_directly_used_mt dce mt
	| DceField(c,cf,stat) -> mark_class dce c; mark_field dce c cf stat
	| DceAccess(t,fa,is_call) -> check_field_access dce t fa is_call
	| DceInstanceCall(c,pl,cf) -> check_instance_call dce c pl cf
	| DceStaticCall(c,cf,arg,args) -> check_static_call dce c cf arg args
	| DceEquality(op,t1,t2) -> check_equality dce op t1 t2
	| DceBinop(op,e1,e2) -> check_binop dce op e1 e2
	| DceArrayWrite(t,op) ->
		begin match t with
		| TDynamic None ->
			check_op dce op;
			check_and_add_feature dce "dynamic_array_write"
		| _ when is_array t -> check_and_add_feature dce "array_write"
		| _ -> check_op dce op
		end
	| DceFieldWrite(fa,op) ->
		check_op dce op;
		begin match fa with
		| FDynamic _ -> check_dynamic_write dce fa
		| FAnon cf ->
			if Meta.has Meta.Optional cf.cf_meta then
				check_anon_optional_write dce fa
			else
				check_anon_write dce fa
		| _ -> assert false
		end
	| DceAdd(t1,t2) ->
		if is_dynamic t1 || is_dynamic t2 then
			check_and_add_feature dce "add_dynamic"
		else if is_string t1 || is_string t2 then
			check_and_add_feature dce "unsafe_string_concat"
	| DceNew c -> mark_new dce c
	| DceArrayRead t -> check_array_read dce t
	| DceExpr e -> expr dce e

external prefetch_sites : dce_site -> dce_site -> unit = "haxe_prefetch_dce" [@@noalloc]

external prefetch_body : texpr array -> unit = "haxe_prefetch_js_field" [@@noalloc]

let mark_body dce c cf = match cf.cf_expr,cf.cf_saved_expr with
	| Some e,Some saved when e == saved.se_expr && c.cl_module.m_extra.m_processed < dce.com.compilation_step ->
		begin match saved.se_dce_sites with
		| Some sites ->
			(* Restored sites are cold. Fetch the site first and its payload
			   halfway through the lookahead, without resolving any types. *)
			let n = Array.length sites in
			for i = 0 to n - 1 do
				if i + 12 < n then prefetch_sites sites.(i + 12) sites.(i + 6);
				mark_site dce sites.(i)
			done
		| None ->
			prefetch_body saved.se_js_hints;
			let sites = index_expr e in
			Array.iter (mark_site dce) sites;
			saved.se_dce_sites <- Some sites
		end
	| Some e,None when dce.track_tries ->
		(* Offline builds skip class snapshots. Remember try-free bodies
		   for stack insertion while marking their expressions. A nested
		   class initializer can only cause an extra check. *)
		dce.has_try <- false;
		expr dce e;
		if not dce.has_try then cf.cf_saved_expr <- Some (mk_saved_expr e false)
	| Some e,Some saved when e == saved.se_expr ->
		prefetch_body saved.se_js_hints;
		expr dce e
	| Some e,_ -> expr dce e
	| _ -> ()

let fix_accessors com =
	List.iter (fun mt -> match mt with
		(* filter empty abstract implementation classes (issue #1885). *)
		| TClassDecl({cl_kind = KAbstractImpl _} as c) when c.cl_ordered_statics = [] && c.cl_ordered_fields = [] && not (Meta.has Meta.Used c.cl_meta) ->
			add_class_flag c CExtern;
		| TClassDecl({cl_kind = KAbstractImpl a} as c) when a.a_enum ->
			let is_runtime_field cf =
				not (has_class_field_flag cf CfEnum)
			in
			(* also filter abstract implementation classes that have only @:enum fields (issue #2858) *)
			if not (List.exists is_runtime_field c.cl_ordered_statics) then
				add_class_flag c CExtern
		| (TClassDecl c) ->
			let rec has_accessor c n stat =
				PMap.mem n (if stat then c.cl_statics else c.cl_fields)
				|| match c.cl_super with Some (csup,_) -> has_accessor csup n stat | None -> false
			in
			let check_prop stat cf =
				(match cf.cf_kind with
				| Var {v_read = AccCall; v_write = a} ->
					let s = "get_" ^ cf.cf_name in
					cf.cf_kind <- Var {v_read = if has_accessor c s stat then AccCall else AccNever; v_write = a}
				| _ -> ());
				(match cf.cf_kind with
				| Var {v_write = AccCall; v_read = a} ->
					let s = "set_" ^ cf.cf_name in
					cf.cf_kind <- Var {v_write = if has_accessor c s stat then AccCall else AccNever; v_read = a}
				| _ -> ())
			in
			List.iter (check_prop true) c.cl_ordered_statics;
			List.iter (check_prop false) c.cl_ordered_fields;
		| _ -> ()
	) com.types

let collect_entry_points dce com =
	List.iter (fun t ->
		let mt = t_infos t in
		mt.mt_meta <- Meta.remove Meta.Used mt.mt_meta;
		match t with
		| TClassDecl c ->
			let keep_class = keep_whole_class dce c && (not (has_class_flag c CExtern) || (has_class_flag c CInterface)) in
			let loop stat cf =
				if keep_class || keep_field dce cf c stat then mark_field dce c cf stat
			in
			List.iter (loop true) c.cl_ordered_statics;
			List.iter (loop false) c.cl_ordered_fields;
			begin match c.cl_constructor with
				| Some cf -> loop false cf
				| None -> ()
			end;
			begin match c.cl_init with
				| Some e when keep_class || Meta.has Meta.KeepInit c.cl_meta ->
					(* create a fake field to deal with our internal logic (issue #3286) *)
					let cf = mk_field "__init__" e.etype e.epos null_pos in
					cf.cf_expr <- Some e;
					loop true cf
				| _ ->
					()
			end;
		| TEnumDecl en when keep_whole_enum dce en ->
			let pop = push_class dce {null_class with cl_module = en.e_module} in
			mark_enum dce en;
			pop()
		| _ ->
			()
	) com.types;
	if dce.debug then begin
		List.iter (fun (c,cf,_) -> match cf.cf_expr with
			| None -> ()
			| Some _ -> print_endline ("[DCE] Entry point: " ^ (s_type_path c.cl_path) ^ "." ^ cf.cf_name)
		) dce.added_fields;
	end

let mark dce =
	let rec loop () =
		match dce.added_fields with
		| [] -> ()
		| cfl ->
			(* Keep the frequently updated stack head in the minor heap for
			   each batch, preserving entries left by caught typing errors. *)
			dce.t_stack <- ref !(dce.t_stack);
			dce.added_fields <- [];
			(* extend to dependent (= overriding/implementing) class fields *)
			List.iter (fun (c,cf,stat) -> mark_dependent_fields dce c cf.cf_name stat) cfl;
			(* mark fields as used *)
			List.iter (fun (c,cf,stat) ->
				let pop = push_class dce c in
				if is_physical_field cf then mark_class dce c;
				mark_field dce c cf stat;
				mark_t dce cf.cf_pos cf.cf_type;
				pop()
			) cfl;
			(* follow expressions to new types/fields *)
			List.iter (fun (c,cf,_) ->
				if not (has_class_flag c CExtern) then begin
					let pop = push_class dce c in
					mark_body dce c cf;
					List.iter (fun cf -> opt dce.follow_expr cf.cf_expr) cf.cf_overloads;
					pop()
				end
			) cfl;
			loop ()
	in
	loop ()

let sweep dce com =
	let rec loop acc types =
		match types with
		| (TClassDecl c) as mt :: l when keep_whole_class dce c ->
			loop (mt :: acc) l
		| (TClassDecl c) as mt :: l ->
			let check_property cf stat =
				let add_accessor_metadata cf =
					if not (Meta.has Meta.Accessor cf.cf_meta) then cf.cf_meta <- (Meta.Accessor,[],c.cl_pos) :: cf.cf_meta
				in
				begin match cf.cf_kind with
				| Var {v_read = AccCall} ->
					begin try
						add_accessor_metadata (PMap.find ("get_" ^ cf.cf_name) (if stat then c.cl_statics else c.cl_fields))
					with Not_found ->
						()
					end
				| _ ->
					()
				end;
				begin match cf.cf_kind with
				| Var {v_write = AccCall} ->
					begin try
						add_accessor_metadata (PMap.find ("set_" ^ cf.cf_name) (if stat then c.cl_statics else c.cl_fields))
					with Not_found ->
						()
					end
				| _ ->
					()
				end;
			in
			(* add :keep so subsequent filter calls do not process class fields again *)
			c.cl_meta <- (mk_keep_meta c.cl_pos) :: c.cl_meta;
 			c.cl_ordered_statics <- List.filter (fun cf ->
				let b = keep_field dce cf c true in
				if not b then begin
					if dce.debug then print_endline ("[DCE] Removed field " ^ (s_type_path c.cl_path) ^ "." ^ (cf.cf_name));
					check_property cf true;
					c.cl_statics <- PMap.remove cf.cf_name c.cl_statics;
				end;
				b
			) c.cl_ordered_statics;
			c.cl_ordered_fields <- List.filter (fun cf ->
				let b = keep_field dce cf c false in
				if not b then begin
					if dce.debug then print_endline ("[DCE] Removed field " ^ (s_type_path c.cl_path) ^ "." ^ (cf.cf_name));
					check_property cf false;
					c.cl_fields <- PMap.remove cf.cf_name c.cl_fields;
				end;
				b
			) c.cl_ordered_fields;
			(match c.cl_constructor with Some cf when not (keep_field dce cf c false) -> c.cl_constructor <- None | _ -> ());
			let inef cf = is_physical_field cf in
			let has_non_extern_fields = List.exists inef c.cl_ordered_fields || List.exists inef c.cl_ordered_statics in
			(* we keep a class if it was used or has a used field *)
			if Meta.has Meta.Used c.cl_meta || has_non_extern_fields then loop (mt :: acc) l else begin
				(match c.cl_init with
				| Some f when Meta.has Meta.KeepInit c.cl_meta ->
					(* it means that we only need the __init__ block *)
					add_class_flag c CExtern;
					loop (mt :: acc) l
				| _ ->
					if dce.debug then print_endline ("[DCE] Removed class " ^ (s_type_path c.cl_path));
					loop acc l)
			end
 		| (TEnumDecl en) as mt :: l when Meta.has Meta.Used en.e_meta || en.e_extern || keep_whole_enum dce en ->
			loop (mt :: acc) l
		| TEnumDecl e :: l ->
			if dce.debug then print_endline ("[DCE] Removed enum " ^ (s_type_path e.e_path));
			loop acc l
		| mt :: l ->
			loop (mt :: acc) l
		| [] ->
			acc
	in
	com.types <- loop [] (List.rev com.types)

let run ~track_tries com main mode =
	let full = mode = DceFull in
	let rec dce = {
		com = com;
		full = full;
		dependent_types = Hashtbl.create 0;
		std_dirs = if full then [] else List.map Path.get_full_path com.std_path;
		debug = Common.defined com Define.DceDebug;
		added_fields = [];
		follow_expr = (fun e -> expr dce e);
		marked_fields = [];
		marked_maybe_fields = [];
		marked_constructors = Array.make 1024 null_class;
		marked_core_types = Array.make 64 [];
		track_tries;
		has_try = false;
		t_stack = ref [];
		ts_stack = [];
		features = Hashtbl.create 0;
		feature_lengths_seen = Array.make 256 false;
		curclass = null_class;
	} in
	List.iter (fun m ->
		List.iter (fun (s,v) ->
			dce.feature_lengths_seen.(String.length s land 255) <- true;
			if Hashtbl.mem dce.features s then Hashtbl.replace dce.features s (v :: Hashtbl.find dce.features s)
			else Hashtbl.add dce.features s [v]
		) m.m_extra.m_if_feature;
	) com.modules;

	(* first step: get all entry points, which is the main method and all class methods which are marked with @:keep *)
	collect_entry_points dce com;

	(* second step: initiate DCE passes and keep going until no new fields were added *)
	mark dce;

	(* third step: filter types *)
	if mode <> DceNo then sweep dce com;

	(* extra step to adjust properties that had accessors removed (required for Php and Cpp) *)
	fix_accessors com;

	(* remove "override" from fields that do not override anything anymore *)
	List.iter (fun mt -> match mt with
		| TClassDecl c ->
			List.iter (fun cf ->
				if has_class_field_flag cf CfOverride then begin
					let rec loop c =
						match c.cl_super with
						| Some (csup,_) when PMap.mem cf.cf_name csup.cl_fields -> true
						| Some (csup,_) -> loop csup
						| None -> false
					in
					let b = loop c in
					if not b then remove_class_field_flag cf CfOverride;
				end
			) c.cl_ordered_fields;
		| _ -> ()
	) com.types;

	(*
		Mark extern classes as really used if they are extended by non-extern ones.
	*)
	List.iter (function
		| TClassDecl ({cl_super = Some (csup, _)} as c) when not (has_class_flag c CExtern) && (has_class_flag csup CExtern) ->
			mark_directly_used_class dce csup
		| TClassDecl c when not (has_class_flag c CExtern) && c.cl_implements <> [] ->
			List.iter (fun (iface,_) -> if ((has_class_flag iface CExtern)) then mark_directly_used_class dce iface) c.cl_implements;
		| _ -> ()
	) com.types;

	(* cleanup added fields metadata - compatibility with compilation server *)
	List.iter (fun cf -> cf.cf_meta <- Meta.remove Meta.Used cf.cf_meta) dce.marked_fields;
	List.iter (fun cf -> cf.cf_meta <- Meta.remove Meta.MaybeUsed cf.cf_meta) dce.marked_maybe_fields

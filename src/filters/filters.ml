(*
	The Haxe Compiler
	Copyright (C) 2005-2019  Haxe Foundation

	This program is free software; you can redistribute it and/or
	modify it under the terms of the GNU General Public License
	as published by the Free Software Foundation; either version 2
	of the License, or (at your option) any later version.

	This program is distributed in the hope that it will be useful,
	but WITHOUT ANY WARRANTY; without even the implied warranty of
	MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
	GNU General Public License for more details.

	You should have received a copy of the GNU General Public License
	along with this program; if not, write to the Free Software
	Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA  02110-1301, USA.
 *)

open Ast
open Common
open Type
open Typecore
open Error
open Globals
open FiltersCommon

let get_native_name = TypeloadCheck.get_native_name

(* PASS 1 begin *)

(* Adds final returns to functions as required by some platforms *)
let rec add_final_return e =
	let rec loop e t =
		let def_return p =
			let c = (match follow t with
				| TAbstract ({ a_path = [],"Int" },_) -> TInt 0l
				| TAbstract ({ a_path = [],"Float" },_) -> TFloat "0."
				| TAbstract ({ a_path = [],"Bool" },_) -> TBool false
				| _ -> TNull
			) in
			{ eexpr = TReturn (Some { eexpr = TConst c; epos = p; etype = t }); etype = t_dynamic; epos = p }
		in
		match e.eexpr with
		| TBlock el ->
			(match List.rev el with
			| [] -> e
			| elast :: el ->
				match loop elast t with
				| { eexpr = TBlock el2 } -> { e with eexpr = TBlock ((List.rev el) @ el2) }
				| elast -> { e with eexpr = TBlock (List.rev (elast :: el)) })
		| TReturn _ ->
			e
		| _ ->
			{ e with eexpr = TBlock [e;def_return e.epos] }
	in

	let e = Type.map_expr add_final_return e in

	match e.eexpr with
		| TFunction f ->
			let f = (match follow f.tf_type with
				| TAbstract ({ a_path = [],"Void" },[]) -> f
				| _ -> { f with tf_expr = loop f.tf_expr f.tf_type }
			) in
			{ e with eexpr = TFunction f }
		| _ -> e

module LocalStatic = struct
	let promote_local_static ctx lut v eo =
		let name = Printf.sprintf "%s_%s" ctx.curfield.cf_name v.v_name in
		begin try
			let cf = PMap.find name ctx.curclass.cl_statics in
			display_error ctx.com (Printf.sprintf "The expanded name of this local (%s) conflicts with another static field" name) v.v_pos;
			typing_error ~depth:1 "Conflicting field was found here" cf.cf_name_pos;
		with Not_found ->
			let cf = mk_field name ~static:true v.v_type v.v_pos v.v_pos in
			cf.cf_meta <- (Meta.NoCompletion,[],Globals.null_pos) :: v.v_meta;
			add_class_field_flag cf CfNoLookup;
			begin match eo with
			| None ->
				()
			| Some e ->
				let rec loop e = match e.eexpr with
					| TLocal _ | TFunction _ ->
						typing_error "Accessing local variables in static initialization is not allowed" e.epos
					| TConst (TThis | TSuper) ->
						typing_error "Accessing `this` in static initialization is not allowed" e.epos
					| TReturn _ | TBreak | TContinue ->
						typing_error "This kind of control flow in static initialization is not allowed" e.epos
					| _ ->
						iter loop e
				in
				loop e;
				cf.cf_expr <- Some e
			end;
			TClass.add_field ctx.curclass cf;
			Hashtbl.add lut v.v_id cf
		end

	let find_local_static lut v =
		Hashtbl.find lut v.v_id

	let rec has_local_static e = match e.eexpr with
		| TVar(v,_) | TLocal v when has_var_flag v VStatic -> true
		| TBlock el ->
			prefetch_block el;
			List.exists has_local_static el
		| _ -> check_expr_inline has_local_static e

	let run ctx e =
		if not (has_local_static e) then e else
		let local_static_lut = Hashtbl.create 0 in
		let c = ctx.curclass in
		let rec run e = match e.eexpr with
			| TBlock el ->
				let el = ExtList.List.filter_map (fun e -> match e.eexpr with
					| TVar(v,eo) when has_var_flag v VStatic ->
						promote_local_static ctx local_static_lut v eo;
						None
					| _ ->
						Some (run e)
				) el in
				{ e with eexpr = TBlock el }
			| TLocal v when has_var_flag v VStatic ->
				begin try
					let cf = find_local_static local_static_lut v in
					Texpr.Builder.make_static_field c cf e.epos
				with Not_found ->
					typing_error (Printf.sprintf "Could not find local static %s (id %i)" v.v_name v.v_id) e.epos
				end
			| _ ->
				Type.map_expr run e
		in
		run e
end

(* -------------------------------------------------------------------------- *)
(* CHECK LOCAL VARS INIT *)

let check_local_vars_init ctx e =
	let vars = ref PMap.empty in
	let intersect vl1 vl2 =
		PMap.mapi (fun v t -> t && PMap.find v vl2) vl1
	in
	let join cvars =
		List.iter (fun v -> vars := intersect !vars v) cvars
	in
	let restore old_vars declared =
		(* restore variables declared in this block to their previous state *)
		vars := List.fold_left (fun acc v ->
			try	PMap.add v (PMap.find v old_vars) acc with Not_found -> PMap.remove v acc
		) !vars declared;
	in
	let declared = ref [] in
	let outside_vars = ref IntMap.empty in
	(* Set variables which belong to current function *)
	let set_all_vars () =
		vars := PMap.mapi (fun id is_set -> if IntMap.mem id !outside_vars then is_set else true) !vars
	in
	let rec loop e =
		match e.eexpr with
		| TLocal v ->
			let init = PMap.is_empty !vars || (try PMap.find v.v_id !vars with Not_found -> true) in
			if not init then begin
				if IntMap.mem v.v_id !outside_vars then
					if v.v_name = "this" then warning ctx WVarInit "this might be used before assigning a value to it" e.epos
					else warning ctx WVarInit ("Local variable " ^ v.v_name ^ " might be used before being initialized") e.epos
				else
					if v.v_name = "this" then typing_error "Missing this = value" e.epos
					else typing_error ("Local variable " ^ v.v_name ^ " used without being initialized") e.epos
			end
		| TVar (v,eo) ->
			begin
				match eo with
				| None when v.v_kind = VInlinedConstructorVariable ->
					()
				| None ->
					declared := v.v_id :: !declared;
					vars := PMap.add v.v_id false !vars
				| Some e ->
					loop e
			end
		| TBlock el ->
			let old = !declared in
			let old_vars = !vars in
			declared := [];
			List.iter loop el;
			restore old_vars (List.rev !declared);
			declared := old;
		| TBinop (OpAssign,{ eexpr = TLocal v },e) when PMap.mem v.v_id !vars ->
			begin match (Texpr.skip e).eexpr with
				| TFunction _ ->
					(* We can be sure that the function doesn't execute immediately, so it's fine to
					   consider the local initialized (issue #9919). *)
					vars := PMap.add v.v_id true !vars;
					loop e;
				| _ ->
					loop e;
					vars := PMap.add v.v_id true !vars
			end
		| TIf (e1,e2,eo) ->
			loop e1;
			let vbase = !vars in
			loop e2;
			(match eo with
			| None -> vars := vbase
			(* ignore else false cases (they are added by the side-effect handler) *)
			| Some {eexpr = TConst (TBool(false))} -> ()
			| Some e ->
				let v1 = !vars in
				vars := vbase;
				loop e;
				vars := intersect !vars v1)
		| TWhile (cond,e,flag) ->
			(match flag with
			| NormalWhile when (match cond.eexpr with TParenthesis {eexpr = TConst (TBool true)} -> false | _ -> true) ->
				loop cond;
				let old = !vars in
				loop e;
				vars := old;
			| _ ->
				loop e;
				loop cond)
		| TTry (e,catches) ->
			let cvars = List.map (fun (v,e) ->
				let old = !vars in
				loop e;
				let v = !vars in
				vars := old;
				v
			) catches in
			loop e;
			join cvars;
		| TSwitch (e,cases,def) ->
			loop e;
			let cvars = List.map (fun (ec,e) ->
				let old = !vars in
				List.iter loop ec;
				vars := old;
				loop e;
				let v = !vars in
				vars := old;
				v
			) cases in
			(match def with
			| None when (match e.eexpr with TMeta((Meta.Exhaustive,_,_),_) | TParenthesis({eexpr = TMeta((Meta.Exhaustive,_,_),_)}) -> true | _ -> false) ->
				(match cvars with
				| cv :: cvars ->
					PMap.iter (fun i b -> if b then vars := PMap.add i b !vars) cv;
					join cvars
				| [] -> ())
			| None -> ()
			| Some e ->
				loop e;
				join cvars)
		(* mark all reachable vars as initialized, since we don't exit the block  *)
		| TBreak | TContinue | TReturn None ->
			set_all_vars ()
		| TThrow e | TReturn (Some e) ->
			loop e;
			set_all_vars ()
		| TFunction tf ->
			let old = !outside_vars in
			(* Mark all known variables as "outside" so we can ignore their initialization state within the function.
			   We cannot use `vars` directly because we still care about initializations the function might make.
			*)
			PMap.iter (fun i _ -> outside_vars := IntMap.add i true !outside_vars) !vars;
			loop tf.tf_expr;
			outside_vars := old;
		| _ ->
			Type.iter loop e
	in
	loop e;
	e

let mark_switch_break_loops e =
	let add_loop_label n e =
		{ e with eexpr = TMeta ((Meta.LoopLabel,[(EConst(Int(string_of_int n, None)),e.epos)],e.epos), e) }
	in
	let in_switch = ref false in
	let did_found = ref (-1) in
	let num = ref 0 in
	let cur_num = ref 0 in
	let rec run e =
		match e.eexpr with
		| TFunction _ ->
			let old_num = !num in
			num := 0;
				let ret = Type.map_expr run e in
			num := old_num;
			ret
		| TWhile _ | TFor _ ->
			let last_switch = !in_switch in
			let last_found = !did_found in
			let last_num = !cur_num in
			in_switch := false;
			incr num;
			cur_num := !num;
			did_found := -1;
				let new_e = Type.map_expr run e in (* assuming that no loop will be found in the condition *)
				let new_e = if !did_found <> -1 then add_loop_label !did_found new_e else new_e in
			did_found := last_found;
			in_switch := last_switch;
			cur_num := last_num;

			new_e
		| TSwitch _ ->
			let last_switch = !in_switch in
			in_switch := true;
				let new_e = Type.map_expr run e in
			in_switch := last_switch;
			new_e
		| TBreak ->
			if !in_switch then (
				did_found := !cur_num;
				add_loop_label !cur_num e
			) else
				e
		| _ -> Type.map_expr run e
	in
	run e

let check_unification ctx e t =
	begin match e.eexpr,t with
		| TLocal v,TType({t_path = ["cs"],("Ref" | "Out")},_) ->
			(* TODO: this smells of hack, but we have to deal with it somehow *)
			add_var_flag v VCaptured;
		| _ ->
			()
	end;
	e

type expression_checks = {
	mutable uninitialized : bool;
	mutable type_value : bool;
	mutable field : tclass_field;
	mutable possible_tre : bool;
	mutable may_throw : bool;
	mutable may_construct : bool;
	mutable may_write : bool;
	mutable seen_function : bool;
}

(* A negative scan establishes both that there are no static locals
   and that return repair would only collect the three checks below.
   Never force a type before static promotion. *)
let needs_return_passes checks =
	let rec uncertain depth is_return t =
		depth = 0 || match t with
		| TMono {tm_type = Some t} | TLazy {contents = LAvailable t}
		| TAbstract({a_path = [],"Null"},[t]) -> uncertain (depth - 1) is_return t
		| TLazy _ | TType _ -> true
		| _ -> is_return && t == t_dynamic
	in
	let uncertain = uncertain 32 in
	(* map_expr_list copies the suffix of a long list even on identity. *)
	let long l = List.compare_length_with l Texpr.map_expr_list_limit > 0 in
	let rec scan e = match e.eexpr with
		| TLocal v -> has_var_flag v VStatic
		| TVar(v,eo) ->
			if has_var_flag v VStatic then true else
			(match eo with None -> checks.uninitialized <- true; false | Some e -> scan e)
		| TTypeExpr (TClassDecl _) -> checks.type_value <- true; false
		| TField({eexpr = TTypeExpr _},_) -> false
		| TFunction fn ->
			if checks.seen_function then checks.may_write <- true;
			checks.seen_function <- true;
			uncertain false fn.tf_type || scan fn.tf_expr
		| TReturn (Some e) -> uncertain true e.etype || scan e
		| TCall(e,el) ->
			(match e.eexpr with
			| TLocal _ -> checks.possible_tre <- true
			| TField(_,FStatic(_,cf)) when cf == checks.field -> checks.possible_tre <- true
			| _ -> ());
			scan e || scan_list el
		| TBlock el -> prefetch_block el; scan_list el
		| TArrayDecl el | TNew(_,_,el) -> checks.may_construct <- true; scan_list el
		| TBinop((OpAssign | OpAssignOp _),lhs,_) | TUnop((Increment | Decrement),_,lhs) ->
			(match lhs.eexpr with TField _ | TArray _ -> () | _ -> checks.may_write <- true);
			check_expr scan e
		| TThrow _ -> checks.may_throw <- true; check_expr scan e
		| TTry(_,l) -> checks.may_throw <- true; long l || check_expr scan e
		| TObjectDecl l -> checks.may_construct <- true; long l || check_expr scan e
		| TSwitch(_,l,_) ->
			long l || List.exists (fun (el,_) -> long el) l || check_expr scan e
		| _ -> check_expr_inline scan e
	and scan_list el = loop Texpr.map_expr_list_limit el
	and loop depth = function
		| [] -> false
		| e :: el -> depth = 0 || scan e || loop (depth - 1) el
	in
	scan

let rec fix_return_dynamic_from_void_function checks return_is_void =
	let rec loop e = match e.eexpr with
		| TConst _ | TLocal _ | TIdent _ | TBreak | TContinue -> e
		| TVar(_,None) ->
			checks.uninitialized <- true;
			e
		| TField({eexpr = TTypeExpr _},_) ->
			e
		| TTypeExpr (TClassDecl _) ->
			checks.type_value <- true;
			e
		(* TRE handles static calls to this field and recursive local functions.
		   Leave the exact tail-position and eligibility checks to Tre.run. *)
		| TCall({eexpr = TLocal _},_) ->
			checks.possible_tre <- true;
			Type.map_expr loop e
		| TCall({eexpr = TField(_,FStatic(_,cf))},_) when cf == checks.field ->
			checks.possible_tre <- true;
			Type.map_expr loop e
		| TFunction fn ->
			let is_void = ExtType.is_void (follow fn.tf_type) in
			let body = fix_return_dynamic_from_void_function checks is_void fn.tf_expr in
			if body == fn.tf_expr then e else { e with eexpr = TFunction { fn with tf_expr = body } }
		| TReturn (Some return_expr) when return_is_void && t_dynamic == follow return_expr.etype ->
			let return_pos = { e.epos with pmax = return_expr.epos.pmin - 1 } in
			let exprs = [
				loop return_expr;
				{ e with eexpr = TReturn None; epos = return_pos };
			] in
			{ e with
				eexpr = TMeta (
					(Meta.MergeBlock, [], null_pos),
					mk (TBlock exprs) e.etype e.epos
				);
			}
		| _ -> Type.map_expr_inline loop e
	in
	loop

let check_abstract_as_value e =
	let rec loop e =
		match e.eexpr with
		| TField ({ eexpr = TTypeExpr _ }, _) -> ()
		| TTypeExpr(TClassDecl {cl_kind = KAbstractImpl a}) when not (Meta.has Meta.RuntimeValue a.a_meta) ->
			typing_error "Cannot use abstract as value" e.epos
		| _ -> Type.iter loop e
	in
	loop e;
	e

(* PASS 1 end *)

(* PASS 2 begin *)

let remove_generic_base t = match t with
	| TClassDecl c when is_removable_class c ->
		add_class_flag c CExtern;
	| _ ->
		()

(* Removes extern and macro fields, also checks for Void fields *)

let remove_extern_fields com t = match t with
	| TClassDecl c ->
		if not (Common.defined com Define.DocGen) then begin
			c.cl_ordered_fields <- List.filter (fun f ->
				let b = is_removable_field com f in
				if b then c.cl_fields <- PMap.remove f.cf_name c.cl_fields;
				not b
			) c.cl_ordered_fields;
			c.cl_ordered_statics <- List.filter (fun f ->
				let b = is_removable_field com f in
				if b then c.cl_statics <- PMap.remove f.cf_name c.cl_statics;
				not b
			) c.cl_ordered_statics;
		end
	| _ ->
		()

(* PASS 2 end *)

(* PASS 3 begin *)

(* Checks if a private class' path clashes with another path *)
let check_private_path ctx t = match t with
	| TClassDecl c when c.cl_private ->
		let rpath = (fst c.cl_module.m_path,"_" ^ snd c.cl_module.m_path) in
		if ctx.com.type_to_module#mem rpath then typing_error ("This private class name will clash with " ^ s_type_path rpath) c.cl_pos;
	| _ ->
		()

(* Rewrites class or enum paths if @:native metadata is set *)
let apply_native_paths t =
	let get_real_name meta name =
		let name',p = get_native_name meta in
		(Meta.RealPath,[Ast.EConst (Ast.String (name,SDoubleQuotes)), p], p), name'
	in
	let get_real_path meta path =
		let name,p = get_native_name meta in
		(Meta.RealPath,[Ast.EConst (Ast.String (s_type_path path,SDoubleQuotes)), p], p), parse_path name
	in
	try
		(match t with
		| TClassDecl c ->
			let did_change = ref false in
			let field cf = try
				let meta,name = get_real_name cf.cf_meta cf.cf_name in
				cf.cf_name <- name;
				cf.cf_meta <- meta :: cf.cf_meta;
				List.iter (fun cf -> cf.cf_name <- name) cf.cf_overloads;
				did_change := true
			with Not_found ->
				()
			in
			let fields cfs old_map =
				did_change := false;
				List.iter field cfs;
				if !did_change then
					List.fold_left (fun map f -> PMap.add f.cf_name f map) PMap.empty cfs
				else
					old_map
			in
			c.cl_fields <- fields c.cl_ordered_fields c.cl_fields;
			c.cl_statics <- fields c.cl_ordered_statics c.cl_statics;
			let meta,path = get_real_path c.cl_meta c.cl_path in
			c.cl_meta <- meta :: c.cl_meta;
			c.cl_path <- path;
		| TEnumDecl e ->
			let did_change = ref false in
			let field _ ef = try
				let meta,name = get_real_name ef.ef_meta ef.ef_name in
				ef.ef_name <- name;
				ef.ef_meta <- meta :: ef.ef_meta;
				did_change := true;
			with Not_found ->
				()
			in
			PMap.iter field e.e_constrs;
			if !did_change then begin
				let names = ref [] in
				e.e_constrs <- PMap.fold
					(fun ef map ->
						names := ef.ef_name :: !names;
						PMap.add ef.ef_name ef map
					)
					e.e_constrs PMap.empty;
				e.e_names <- !names;
			end;
			let meta,path = get_real_path e.e_meta e.e_path in
			e.e_meta <- meta :: e.e_meta;
			e.e_path <- path;
		| _ ->
			())
	with Not_found ->
		()

(* Adds the __rtti field if required *)
let add_rtti com t =
	let rec has_rtti c =
		Meta.has Meta.Rtti c.cl_meta || match c.cl_super with None -> false | Some (csup,_) -> has_rtti csup
	in
	match t with
	| TClassDecl c when has_rtti c && not (PMap.mem "__rtti" c.cl_statics) ->
		let f = mk_field ~static:true "__rtti" com.basic.tstring c.cl_pos null_pos in
		let str = Genxml.gen_type_string com t in
		f.cf_expr <- Some (mk (TConst (TString str)) f.cf_type c.cl_pos);
		c.cl_ordered_statics <- f :: c.cl_ordered_statics;
		c.cl_statics <- PMap.add f.cf_name f c.cl_statics;
	| _ ->
		()

(* Adds member field initializations as assignments to the constructor *)
let add_field_inits cl_path locals com t =
	let apply c =
		let ethis = mk (TConst TThis) (TInst (c,extract_param_types c.cl_params)) c.cl_pos in
		(* TODO: we have to find a variable name which is not used in any of the functions *)
		let v = alloc_var VGenerated "_g" ethis.etype ethis.epos in
		let need_this = ref false in
		let inits,fields = List.fold_left (fun (inits,fields) cf ->
			match cf.cf_kind,cf.cf_expr with
			| Var _, Some _ -> (cf :: inits, cf :: fields)
			| _ -> (inits, cf :: fields)
		) ([],[]) c.cl_ordered_fields in
		c.cl_ordered_fields <- (List.rev fields);
		match inits with
		| [] -> ()
		| _ ->
			let el = List.map (fun cf ->
				match cf.cf_expr with
				| None -> die "" __LOC__
				| Some e ->
					let lhs = mk (TField({ ethis with epos = cf.cf_pos },FInstance (c,extract_param_types c.cl_params,cf))) cf.cf_type cf.cf_pos in
					cf.cf_expr <- None;
					mk (TBinop(OpAssign,lhs,e)) cf.cf_type e.epos
			) inits in
			let el = if !need_this then (mk (TVar((v, Some ethis))) ethis.etype ethis.epos) :: el else el in
			let cf = match c.cl_constructor with
			| None ->
				let ct = TFun([],com.basic.tvoid) in
				let ce = mk (TFunction {
					tf_args = [];
					tf_type = com.basic.tvoid;
					tf_expr = mk (TBlock el) com.basic.tvoid c.cl_pos;
				}) ct c.cl_pos in
				let ctor = mk_field "new" ct c.cl_pos null_pos in
				ctor.cf_kind <- Method MethNormal;
				{ ctor with cf_expr = Some ce }
			| Some cf ->
				match cf.cf_expr with
				| Some { eexpr = TFunction f } ->
					let bl = match f.tf_expr with {eexpr = TBlock b } -> b | x -> [x] in
					let ce = mk (TFunction {f with tf_expr = mk (TBlock (el @ bl)) com.basic.tvoid c.cl_pos }) cf.cf_type cf.cf_pos in
					{cf with cf_expr = Some ce };
				| _ ->
					die "" __LOC__
			in
			let config = AnalyzerConfig.get_field_config com c cf in
			remove_class_field_flag cf CfPostProcessed;
			Analyzer.Run.run_on_field com config c cf;
			add_class_field_flag cf CfPostProcessed;
			(match cf.cf_expr with
			| Some e ->
				(* This seems a bit expensive, but hopefully constructor expressions aren't that massive. *)
				let e = RenameVars.run cl_path locals e in
				let e = Optimizer.sanitize com e in
				cf.cf_expr <- Some e
			| _ ->
				());
			c.cl_constructor <- Some cf
	in
	match t with
	| TClassDecl c ->
		apply c
	| _ ->
		()

(* Adds the __meta__ field if required *)
let add_meta_field com t = match t with
	| TClassDecl c ->
		(match Texpr.build_metadata com.basic t with
		| None -> ()
		| Some e ->
			add_feature com "has_metadata";
			let cf = mk_field ~static:true "__meta__" e.etype e.epos null_pos in
			cf.cf_expr <- Some e;
			let can_deal_with_interface_metadata () = match com.platform with
				| Cs | Java -> false
				| _ -> true
			in
			if (has_class_flag c CInterface) && not (can_deal_with_interface_metadata()) then begin
				(* borrowed from gencommon, but I did wash my hands afterwards *)
				let path = fst c.cl_path,snd c.cl_path ^ "_HxMeta" in
				let ncls = mk_class c.cl_module path c.cl_pos null_pos in
				ncls.cl_ordered_statics <- cf :: ncls.cl_ordered_statics;
				ncls.cl_statics <- PMap.add cf.cf_name cf ncls.cl_statics;
				com.types <- com.types @ [ TClassDecl ncls ];
				c.cl_meta <- (Meta.Custom ":hasMetadata",[],e.epos) :: c.cl_meta
			end else begin
				c.cl_ordered_statics <- cf :: c.cl_ordered_statics;
				c.cl_statics <- PMap.add cf.cf_name cf c.cl_statics
			end)
	| _ ->
		()

(*
	C# events have special semantics:
	if we have an @:event var field, there should also be add_<name> and remove_<name> methods,
	this filter checks for their existence and also adds some metadata for analyzer and C# generator
*)
let check_cs_events com t = match t with
	| TClassDecl cl when not (has_class_flag cl CExtern) ->
		let check fields f =
			match f.cf_kind with
			| Var { v_read = AccNormal; v_write = AccNormal } when Meta.has Meta.Event f.cf_meta && not (has_class_field_flag f CfPostProcessed) ->
				if (has_class_field_flag f CfPublic) then typing_error "@:event fields must be private" f.cf_pos;

				(* prevent generating reflect helpers for the event in gencommon *)
				f.cf_meta <- (Meta.SkipReflection, [], f.cf_pos) :: f.cf_meta;

				(* type for both add and remove methods *)
				let tmeth = (tfun [f.cf_type] com.basic.tvoid) in

				let process_event_method name =
					let m = try PMap.find name fields with Not_found -> typing_error ("Missing event method: " ^ name) f.cf_pos in

					(* check method signature *)
					begin
						try
							type_eq EqStrict m.cf_type tmeth
						with Unify_error el ->
							List.iter (fun e -> com.error (unify_error_msg (print_context()) e) m.cf_pos) el
					end;

					(*
						add @:pure(false) to prevent purity inference, because empty add/remove methods
						have special meaning here and they are always impure
					*)
					m.cf_meta <- (Meta.Pure,[EConst(Ident "false"),f.cf_pos],f.cf_pos) :: (Meta.Custom ":cs_event_impl",[],f.cf_pos) :: m.cf_meta;

					(* add @:keep to event methods if the event is kept *)
					if Meta.has Meta.Keep f.cf_meta && not (Meta.has Meta.Keep m.cf_meta) then
						m.cf_meta <- (Dce.mk_keep_meta f.cf_pos) :: m.cf_meta;
				in
				process_event_method ("add_" ^ f.cf_name);
				process_event_method ("remove_" ^ f.cf_name)
			| _ ->
				()
		in
		List.iter (check cl.cl_fields) cl.cl_ordered_fields;
		List.iter (check cl.cl_statics) cl.cl_ordered_statics
	| _ ->
		()

(* Removes interfaces tagged with @:remove metadata *)
let check_remove_metadata t = match t with
	| TClassDecl c ->
		c.cl_implements <- List.filter (fun (c,_) -> not (Meta.has Meta.Remove c.cl_meta)) c.cl_implements;
	| _ ->
		()

(* Checks for Void class fields *)
let check_void_field t = match t with
	| TClassDecl c ->
		let check f =
			match follow f.cf_type with TAbstract({a_path=[],"Void"},_) -> typing_error "Fields of type Void are not allowed" f.cf_pos | _ -> ();
		in
		List.iter check c.cl_ordered_fields;
		List.iter check c.cl_ordered_statics;
	| _ ->
		()

(* Interfaces have no 'super', but can extend many other interfaces.
   This makes the first extended (implemented) interface the super for efficiency reasons (you can get one for 'free')
   and leaves the remaining ones as 'implemented' *)
let promote_first_interface_to_super t = match t with
	| TClassDecl c when (has_class_flag c CInterface) ->
		begin match c.cl_implements with
		| ({ cl_path = ["cpp";"rtti"],_ },_ ) :: _ -> ()
		| first_interface  :: remaining ->
			c.cl_super <- Some first_interface;
			c.cl_implements <- remaining
		| _ -> ()
		end
	| _ ->
		()

let commit_features com t =
	let m = (t_infos t).mt_module in
	Hashtbl.iter (fun k v ->
		Common.add_feature com k;
	) m.m_extra.m_features

let check_reserved_type_paths ctx t =
	let check path pos =
		if List.mem path ctx.com.config.pf_reserved_type_paths then begin
			warning ctx WReservedTypePath ("Type path " ^ (s_type_path path) ^ " is reserved on this target") pos
		end
	in
	match t with
	| TClassDecl c when not (has_class_flag c CExtern) -> check c.cl_path c.cl_pos
	| TEnumDecl e when not e.e_extern -> check e.e_path e.e_pos
	| _ -> ()

(* PASS 3 end *)

let is_cached com t =
	let m = (t_infos t).mt_module.m_extra in
	m.m_processed <> 0 && m.m_processed < com.compilation_step

let apply_filters_once ctx filters t =
	if not (is_cached ctx.com t) then run_expression_filters None ctx filters t

let iter_expressions fl mt =
	match mt with
	| TClassDecl c ->
		let field cf = match cf.cf_expr with
			| None -> ()
			| Some e -> List.iter (fun f -> f e) fl
		in
		List.iter field c.cl_ordered_statics;
		List.iter field c.cl_ordered_fields;
		(match c.cl_constructor with None -> () | Some cf -> field cf)
	| _ ->
		()

let filter_timer detailed s =
	Timer.timer (if detailed then "filters" :: s else ["filters"])

let timer_label detailed s =
	if detailed then Some ("filters" :: s)
	else None

module ForRemap = struct
	let rec needs_remap_or_lazifier e = match e.eexpr with
		| TFor _ | TVar({v_kind = VExtractorVariable},Some _) -> true
		| TBlock el ->
			prefetch_block el;
			List.exists needs_remap_or_lazifier el
		| _ -> check_expr_inline needs_remap_or_lazifier e

	(* Recheck mutable types and declarations at the point of use. Only
	   follow aliases that cannot force a lazy type or substitute parameters. *)
	let rec uncertain impl depth t =
		depth = 0 || match t with
		| TMono {tm_type = Some t} | TLazy {contents = LAvailable t}
		| TAbstract({a_path = [],"Null"},[t])
		| TType({t_params = []; t_type = t},_) -> uncertain impl (depth - 1) t
		| TLazy _ | TType _ -> true
		| TAbstract(a,_) -> if impl then a.a_impl <> None else Meta.has Meta.MultiType a.a_meta
		| _ -> false

	let rec receiver e = uncertain false 32 e.etype || match e.eexpr with
		| TCast(e,None) -> receiver e
		| TLocal {v_extra = Some {v_expr = Some e}} -> uncertain false 32 e.etype
		| _ -> false

	let rec callee e = match e.eexpr with
		| TCast(e,None) -> callee e
		| TField(e,_) -> receiver e
		| _ -> false

	let needs_filter = function
		| TVar({v_kind = VExtractorVariable},Some _) | TNew({cl_kind = KAbstractImpl _},_,_) -> true
		| TCall({eexpr = TField(e,FStatic({cl_path = [],"Std"},{cf_name = "string"}))},[arg]) ->
			uncertain true 32 arg.etype || receiver e
		| TCall(e,_) -> callee e
		| _ -> false

	(* Index only whole immutable bodies. A cast with a target type hides
	   its operand from deprecation checking. Long lists are copied even
	   by an identity map and must go through the ordinary filters. *)
	let create_checks () =
		(* Avoid allocating the index for small incremental compilations. *)
		let warmup = ref 32 and complete = ref false in
		let table = ref [||] and sites = ref [||] in
		let slot e = (e.epos.pmin lxor (e.epos.pmax * 65599)) land 32767 in
		(* Each complete range is the original root, the live sites, and
		   a private terminator. Roll back incomplete ranges on overflow. *)
		let stop = mk TBreak t_dynamic null_pos in
		let first = ref 0 and last = ref 1 in
		let add site =
			if !last + 1 >= Array.length !sites then complete := false else begin
				!sites.(!last) <- site;
				incr last
			end
		in
		let long l = List.compare_length_with l Texpr.map_expr_list_limit > 0 in
		let record site = if !complete then match site.eexpr with
			| TFor _ | TCast(_,Some _) ->
				complete := false
			| TTry(_,l) -> if long l then complete := false
			| TObjectDecl l -> if long l then complete := false
			| TSwitch(_,l,_) ->
				if long l || List.exists (fun (el,_) -> long el) l then complete := false
			| TCall({eexpr = TField(e,fa)},el) ->
				if long el then complete := false
				else if (match fa,el with
					| FStatic _,[{etype = TAbstract _ | TType _ | TLazy _ | TMono _}] -> true
					| _ -> false)
					|| (match e.eexpr with TLocal _ | TCast(_,None) -> true | _ -> false)
					|| (match e.etype with TMono _ | TLazy _ | TType _ | TAbstract _ -> true | _ -> false)
				then add site
			| TCall({eexpr = TCast(_,None)},el) | TNew(_,_,el) ->
				if long el then complete := false else add site
			| TVar(_,Some _) -> add site
			| TBlock el | TArrayDecl el | TCall(_,el) -> if long el then complete := false
			| _ -> ()
		in
		let rec insert i n =
			if !table.(i) < 0 || n = 0 then !table.(i) <- !first
			else insert ((i + 1) land 32767) (n - 1)
		in
		let finish e =
			if !warmup > 0 then begin
				decr warmup;
				if !warmup = 0 then begin
					table := Array.make 32768 (-1);
					sites := Array.make 131072 stop;
					first := 0
				end
			end else if !complete then begin
				!sites.(!first) <- e;
				!sites.(!last) <- stop;
				insert (slot e) 7;
				first := !last + 1
			end;
			last := !first + 1;
			complete := !last < Array.length !sites
		in
		let rec clean i =
			let site = !sites.(i) in
			site == stop || (not (needs_filter site.eexpr) && clean (i + 1))
		in
		let rec find e i n =
			let j = !table.(i) in
			j >= 0 && (if !sites.(j) == e then clean (j + 1)
				else n > 0 && find e ((i + 1) land 32767) (n - 1))
		in
		let skip e = !warmup = 0 && find e (slot e) 7 in
		let clear () =
			table := [||];
			sites := [||];
			complete := false;
			warmup := 32
		in
		record,finish,skip,clear

	let apply ctx e =
		let rec loop e = match e.eexpr with
		| TFor(v,e1,e2) ->
			let e1 = loop e1 in
			let e2 = loop e2 in
			let iterator = ForLoop.IterationKind.of_texpr ctx e1 (ForLoop.get_unroll_params_t ctx e2) e.epos in
			let restore = save_locals ctx in
			let e = ForLoop.IterationKind.to_texpr ctx v iterator e2 e.epos in
			restore();
			begin match e.eexpr with
			| TFor _ -> for_remap ctx.com.basic v e1 e2 e.epos
			| _ -> e
			end
		| _ ->
			Type.map_expr loop e
		in
		loop e
end

let destruction ~save_state tctx detail_times main locals =
	let com = tctx.com in
	let t = filter_timer detail_times ["type 2"] in
	(* PASS 2: type filters pre-DCE *)
	List.iter (fun t ->
		remove_generic_base t;
		remove_extern_fields com t;
		(* check @:remove metadata before DCE so it is ignored there (issue #2923) *)
		check_remove_metadata t;
	) com.types;
	t();
	com.stage <- CDceStart;
	let t = filter_timer detail_times ["dce"] in
	(* DCE *)
	let dce_mode = try Common.defined_value com Define.Dce with _ -> "no" in
	let dce_mode = match dce_mode with
		| "full" -> if Common.defined com Define.Interp then Dce.DceNo else DceFull
		| "std" -> DceStd
		| "no" -> DceNo
		| _ -> failwith ("Unknown DCE mode " ^ dce_mode)
	in
	Dce.run ~track_tries:(not save_state) com main dce_mode;
	t();
	com.stage <- CDceDone;
	(* PASS 3: type filters post-DCE *)
	List.iter
		(run_expression_filters
			~ignore_processed_status:true
			(timer_label detail_times [])
			tctx
			(* This has to run after DCE, or otherwise its condition always holds. *)
			["insert_save_stacks",Exceptions.insert_save_stacks tctx]
		)
		com.types;
	let type_filters = [
		Exceptions.patch_constructors tctx; (* TODO: I don't believe this should load_instance anything at this point... *)
		check_private_path tctx;
		apply_native_paths;
		add_rtti com;
		(match com.platform with | Java | Cs -> (fun _ -> ()) | _ -> (fun mt -> add_field_inits tctx.curclass.cl_path locals com mt));
		(match com.platform with Hl -> (fun _ -> ()) | _ -> add_meta_field com);
		check_void_field;
		(match com.platform with | Cpp -> promote_first_interface_to_super | _ -> (fun _ -> ()));
		commit_features com;
		(if com.config.pf_reserved_type_paths <> [] then check_reserved_type_paths tctx else (fun _ -> ()));
	] in
	let type_filters = match com.platform with
		| Cs -> type_filters @ [ fun t -> InterfaceProps.run t ]
		| _ -> type_filters
	in
	let t = filter_timer detail_times ["type 3"] in
	List.iter (fun t ->
		begin match t with
		| TClassDecl c ->
			tctx.curclass <- c
		| _ ->
			()
		end;
		List.iter (fun f -> f t) type_filters
	) com.types;
	t();
	com.callbacks#run com.callbacks#get_after_filters;
	com.stage <- CFilteringDone

let update_cache_dependencies com t =
	let visited_anons = ref [] in
	let rec check_t m t = match t with
		| TInst(c,tl) ->
			add_dependency m c.cl_module;
			List.iter (check_t m) tl;
		| TEnum(en,tl) ->
			add_dependency m en.e_module;
			List.iter (check_t m) tl;
		| TType(t,tl) ->
			add_dependency m t.t_module;
			List.iter (check_t m) tl;
		| TAbstract(a,tl) ->
			add_dependency m a.a_module;
			List.iter (check_t m) tl;
		| TFun(targs,tret) ->
			List.iter (fun (_,_,t) -> check_t m t) targs;
			check_t m tret;
		| TAnon an ->
			if not (List.memq an !visited_anons) then begin
				visited_anons := an :: !visited_anons;
				PMap.iter (fun _ cf -> check_t m cf.cf_type) an.a_fields
			end
		| TMono r ->
			begin match r.tm_type with
				| Some t ->
					check_t m t
				| _ ->
					(* Bind any still open monomorph that's part of a signature to Dynamic now (issue #10653) *)
					Monomorph.do_bind r t_dynamic;
		end
		| TLazy f ->
			check_t m (lazy_type f)
		| TDynamic None ->
			()
		| TDynamic (Some t) ->
			check_t m t
	in
	let rec check_field m cf =
		check_t m cf.cf_type;
		List.iter (check_field m) cf.cf_overloads
	in
	match t with
		| TClassDecl c ->
			List.iter (check_field c.cl_module) c.cl_ordered_statics;
			List.iter (check_field c.cl_module) c.cl_ordered_fields;
			(match c.cl_constructor with None -> () | Some cf -> check_field c.cl_module cf);
		| _ ->
			()

(* Saves a class state so it can be restored later, e.g. after DCE or native path rewrite *)
let save_class_state ~save_state ~js_buffer ctx t =
	(* Update m_processed here. This means that nothing should add a dependency afterwards because
	   then the module is immediately considered uncached again *)
	(t_infos t).mt_module.m_extra.m_processed <- ctx.com.compilation_step;
	match t with
	| TClassDecl c when not save_state ->
		(* The final offline compilation won't restore these classes. Mark
		   the fields as usual without retaining a snapshot of every local. *)
		let mark cf = add_class_field_flag cf CfPostProcessed in
		let field cf =
			mark cf;
			List.iter mark cf.cf_overloads
		in
		Option.may field c.cl_constructor;
		List.iter field c.cl_ordered_fields;
		List.iter field c.cl_ordered_statics
	| TClassDecl c ->
		let vars = ref [] in
		let has_try = ref false in
		let count = ref 0 in
		let add v = vars := (v, v.v_type) :: !vars in
		let rec save_vars e =
			if !count < Array.length js_buffer then begin
				js_buffer.(!count) <- e;
				incr count
			end;
			match e.eexpr with
				| TFunction fn ->
					List.iter (fun (v, _) -> add v) fn.tf_args;
					save_vars fn.tf_expr
				| TVar (v, e) ->
					add v;
					Option.may save_vars e
				| TTry _ ->
					has_try := true;
					iter save_vars e
				| _ ->
					iter save_vars e
		in
		let save_field f =
			add_class_field_flag f CfPostProcessed;
			f,f.cf_name,f.cf_kind,f.cf_expr,f.cf_type,f.cf_meta,f.cf_params
		in
		(* Only the declarations are stable. Keep their order, including
		   duplicates, and snapshot each current type again on every save. *)
		let rec collect before acc entries =
			if entries == before then acc else match entries with
			| (v,_) :: rest -> collect before (v :: acc) rest
			| [] -> assert false
		in
		let save_expr e =
			has_try := false;
			count := 0;
			save_vars e;
			let js_hints = if !count = 0 then [||] else Array.sub js_buffer 0 !count in
			mk_saved_expr ~js_hints e !has_try
		in
		let mk_field_restore f =
			f.cf_saved_expr <- (match f.cf_expr,f.cf_saved_expr with
			| Some e,Some saved when e == saved.se_expr && Array.length saved.se_js_hints > 0 && Array.length js_buffer > 0 ->
				let locals = match saved.se_locals with
					| Some locals ->
						List.iter add locals;
						saved.se_locals
					| None ->
						let before = !vars in
						count := Array.length js_buffer;
						save_vars e;
						Some (collect before [] !vars)
				in
				(* Deprecation targets depend only on the immutable body shape. *)
				Some {saved with se_locals = locals; se_purity_sites = None; se_dce_sites = None}
			| _ -> Option.map save_expr f.cf_expr);
			save_field f,f.cf_overloads,List.map save_field f.cf_overloads
		in
		let restore (f,name,kind,expr,t,meta,params) =
			(* Most saved fields and locals are unchanged. Avoid the GC write
			   barrier on these long-lived objects when restoring a module. *)
			if f.cf_name != name then f.cf_name <- name;
			if f.cf_kind != kind then f.cf_kind <- kind;
			if f.cf_expr != expr then f.cf_expr <- expr;
			if f.cf_type != t then f.cf_type <- t;
			if f.cf_meta != meta then f.cf_meta <- meta;
			if f.cf_params != params then f.cf_params <- params;
			f
		in
		let restore_field (field,overloads,saved) =
			let f = restore field in
			List.iter (fun field -> ignore (restore field)) saved;
			if f.cf_overloads != overloads then f.cf_overloads <- overloads
		in
		let mk_pmap lst =
			List.fold_left (fun pmap f -> PMap.add f.cf_name f pmap) empty_class_fields lst
		in

		let meta = c.cl_meta and path = c.cl_path and ext = (has_class_flag c CExtern) in
		let sup = c.cl_super and impl = c.cl_implements in
		let ctor = c.cl_constructor and fields = c.cl_ordered_fields and statics = c.cl_ordered_statics in
		let csr = Option.map mk_field_restore ctor in
		let ofr = List.map mk_field_restore fields in
		let osr = List.map mk_field_restore statics in
		(* Rebuild from the ordered lists after restoring names, as before.
		   Both the lists and their persistent indexes can be reused on later requests. *)
		let field_map = lazy (mk_pmap fields) and static_map = lazy (mk_pmap statics) in
		let init = c.cl_init in
		count := Array.length js_buffer;
		Option.may save_vars init;
		c.cl_restore <- (fun() ->
			c.cl_super <- sup;
			c.cl_implements <- impl;
			c.cl_meta <- meta;
			if ext then add_class_flag c CExtern else remove_class_flag c CExtern;
			c.cl_path <- path;
			c.cl_init <- init;
			List.iter restore_field ofr;
			c.cl_ordered_fields <- fields;
			List.iter restore_field osr;
			c.cl_ordered_statics <- statics;
			c.cl_fields <- Lazy.force field_map;
			c.cl_statics <- Lazy.force static_map;
			Option.may restore_field csr;
			c.cl_constructor <- ctor;
			c.cl_descendants <- [];
			List.iter (fun (v,t) -> if v.v_type != t then v.v_type <- t) !vars;
		)
	| TEnumDecl en ->
		let path = en.e_path in
		en.e_restore <- (fun () ->
			let rec loop acc = function
				| [] ->
					en.e_path <- path;
				| (Meta.RealPath,[Ast.EConst (Ast.String(path,_)),_],_) :: l ->
					en.e_path <- Ast.parse_path path;
					en.e_meta <- (List.rev acc) @ l;
				| x :: l -> loop (x::acc) l
			in
			loop [] en.e_meta
		)
	| TTypeDecl td ->
		let path = td.t_path in
		td.t_restore <- (fun () ->
			td.t_path <- path
		);
	| TAbstractDecl a ->
		let path = a.a_path in
		a.a_restore <- (fun () ->
			a.a_path <- path;
			a.a_meta <- List.filter (fun (m,_,_) -> m <> Meta.ValueUsed) a.a_meta
		)

let run ?(save_state=true) ~skip ~clear tctx main before_destruction =
	let com = tctx.com in
	let detail_times = Common.defined com DefineList.FilterTimes in
	let new_types = List.filter (fun t ->
		let cached = is_cached com t in
		begin match t with
			| TClassDecl cls ->
				List.iter (fun (iface,_) -> add_descendant iface cls) cls.cl_implements;
				begin match cls.cl_super with
					| Some (csup,_) -> add_descendant csup cls
					| None -> ()
				end;
				(* Save cf_expr_unoptimized early: We want to inline with the original expression
				   on the next compilation. *)
				if not cached then begin
					let field cf =
						cf.cf_expr_unoptimized <- cf.cf_expr
					in
					List.iter field cls.cl_ordered_fields;
					List.iter field cls.cl_ordered_statics;
					Option.may field cls.cl_constructor;
				end;
			| _ -> ()
		end;
		not cached
	) com.types in
	(* IMPORTANT:
	    There may be types in new_types which have already been post-processed, but then had their m_processed flag unset
		because they received an additional dependency. This could happen in cases such as @:generic methods in #10635.
		It is important that all filters from here up to save_class_state only process fields which do not have the
		CfPostProcessed flag set.

		This is mostly covered by run_expression_filters already, but any new additions which don't utilize that have to
		be aware of this.
	*)
	NullSafety.run com new_types;
	(* PASS 1: general expression filters *)
	(* Only remapping a loop can introduce new extractors here. *)
	let remap = ref false in
	let skip_body = ref false in
	let filters = [
		"ForRemap",(fun e ->
			skip_body := not detail_times && skip e;
			remap := not !skip_body && ForRemap.needs_remap_or_lazifier e;
			if !remap then ForRemap.apply tctx e else e);
		"VarLazifier",(fun e -> if !remap then VarLazifier.apply com e else e);
		"handle_abstract_casts",(fun e -> if !skip_body then e else AbstractCast.handle_abstract_casts tctx e);
	] in
	List.iter (run_expression_filters (timer_label detail_times ["expr 0"]) tctx filters) new_types;
	clear();
	(* Collect the prerequisites for the next three checks while fixing
	   returns. Keep the checks in order so diagnostics are unchanged. *)
	let checks = {uninitialized = false; type_value = false; field = tctx.curfield; possible_tre = false; may_throw = false; may_construct = false; may_write = false; seen_function = false} in
	let fix_returns = fix_return_dynamic_from_void_function checks true in
	let tre = if defined com Define.AnalyzerOptimize then Tre.run tctx else (fun e -> e) in
	let reset_checks () =
		checks.may_throw <- false;
		checks.may_construct <- false;
		checks.may_write <- false;
		checks.seen_function <- false;
		checks.uninitialized <- false;
		checks.type_value <- false;
		checks.field <- tctx.curfield;
		checks.possible_tre <- false
	in
	let scan = needs_return_passes checks in
	let repair = ref false in
	(* Constant folding and sanitation only remove or wrap these sites.
	   A new body from TRE or inlining must be scanned from scratch. *)
	let invalidate () =
		checks.may_throw <- true;
		checks.may_construct <- true;
		checks.may_write <- true
	in
	let filters = [
		"local_statics",(fun e ->
			reset_checks ();
			repair := detail_times || scan e;
			if !repair then LocalStatic.run tctx e else e);
		"fix_return_dynamic_from_void_function",(fun e ->
			if !repair then (reset_checks (); invalidate (); fix_returns e) else e);
		"check_local_vars_init",(fun e -> if checks.uninitialized then check_local_vars_init tctx e else e);
		"check_abstract_as_value",(fun e -> if checks.type_value then check_abstract_as_value e else e);
		"Tre",(fun e -> if checks.possible_tre || checks.field != tctx.curfield then begin
			let e' = tre e in
			if e' != e then invalidate ();
			e'
		end else e);
		"reduce_expression",Optimizer.reduce_expression ~on_inline:invalidate tctx;
		"inline_constructors",(fun e ->
			if not checks.may_construct then e else
			let e' = InlineConstructors.inline_constructors tctx e in
			if e' != e then invalidate ();
			e');
		"Exceptions_filter",(let filter = Exceptions.filter tctx in
			fun e -> if checks.may_throw then filter e else e);
		"captured_vars",(fun e ->
			if com.platform <> Js || checks.may_throw || checks.may_write ||
				(checks.seen_function && (match e.eexpr with TFunction _ -> false | _ -> true)) ||
				detail_times then CapturedVars.captured_vars com e else e);
	] in
	let filters =
		match com.platform with
		| Cs ->
			SetHXGen.run_filter com new_types;
			filters
		| Java when not (Common.defined com Jvm)->
			SetHXGen.run_filter com new_types;
			filters
		| _ -> filters
	in
	List.iter (run_expression_filters (timer_label detail_times ["expr 1"]) tctx filters) new_types;
	(* PASS 1.5: pre-analyzer type filters *)
	let filters =
		match com.platform with
		| Cs ->
			[
				check_cs_events tctx.com;
				DefaultArguments.run com;
			]
		| Java ->
			[
				DefaultArguments.run com;
			]
		| _ ->
			[]
	in
	let t = filter_timer detail_times ["type 1"] in
	List.iter (fun f -> List.iter f new_types) filters;
	t();
	com.stage <- CAnalyzerStart;
	if com.platform <> Cross then Analyzer.Run.run_on_types com new_types;
	com.stage <- CAnalyzerDone;
	let locals = RenameVars.init com in
	(* Neither final returns nor renaming can introduce a break. *)
	let has_break = ref false in
	let sanitize = Optimizer.sanitize ~on_break:(fun () -> has_break := true) com in
	let filters = [
		"sanitize",(fun e -> has_break := false; sanitize e);
		"add_final_return",if com.config.pf_add_final_return then add_final_return else (fun e -> e);
		"RenameVars",(match com.platform with
		| Eval -> (fun e -> e)
		| _ -> (fun e -> RenameVars.run tctx.curclass.cl_path locals e));
		"mark_switch_break_loops",(fun e -> if !has_break then mark_switch_break_loops e else e);
	] in
	List.iter (run_expression_filters (timer_label detail_times ["expr 2"]) tctx filters) new_types;
	let t = filter_timer detail_times ["callbacks"] in
	com.callbacks#run com.callbacks#get_before_save; (* macros onGenerate etc. *)
	t();
	com.stage <- CSaveStart;
	let t = filter_timer detail_times ["save state"] in
	(* Record a bounded prefix in the existing snapshot walk. JS can warm
	   each saved body without another traversal or retaining generated nodes. *)
	let js_buffer = if save_state && com.platform = Js then Array.make 4096 (null t_dynamic null_pos) else [||] in
	List.iter (fun mt ->
		update_cache_dependencies com mt;
		save_class_state ~save_state ~js_buffer tctx mt
	) new_types;
	t();
	com.stage <- CSaveDone;
	let t = filter_timer detail_times ["callbacks"] in
	com.callbacks#run com.callbacks#get_after_save; (* macros onGenerate etc. *)
	t();
	before_destruction();
	destruction ~save_state tctx detail_times main locals

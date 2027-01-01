open Globals
open Type
open Typecore
open Common
open Ast

type rename_init = {
	mutable ri_scope : var_scope;
	mutable ri_hoisting : bool;
	mutable ri_no_shadowing : bool;
	mutable ri_no_catch_var_shadowing : bool;
	mutable ri_switch_cases_no_blocks : bool;
	ri_reserved : (string,unit) Hashtbl.t;
	mutable ri_reserve_current_top_level_symbol : bool;
}

(**
	For initialization.
	Make the `name` a reserved word.
	No local variable will be allowed to have such name.
*)
let reserve_init ri name =
	Hashtbl.replace ri.ri_reserved name ()

(**
	Make all module-level names reserved.
	No local variable will have a name matching a module-level declaration.
*)
let reserve_all_types ri com path_to_name =
	List.iter (fun mt ->
		let tinfos = t_infos mt in
		let native_name = try fst (TypeloadCheck.get_native_name tinfos.mt_meta) with Not_found -> path_to_name tinfos.mt_path in
		match mt with
		| TClassDecl c when native_name = "" ->
			List.iter (fun cf ->
				let native_name = try fst (TypeloadCheck.get_native_name cf.cf_meta) with Not_found -> cf.cf_name in
				reserve_init ri native_name
			) c.cl_ordered_statics
		| TClassDecl { cl_kind = KModuleFields m; cl_ordered_statics = fl } ->
			let prefix = Path.flat_path m.m_path ^ "_" in
			List.iter (fun cf ->
				let name = try fst (TypeloadCheck.get_native_name cf.cf_meta) with Not_found -> prefix ^ cf.cf_name in
				reserve_init ri name
			) fl
		| _ ->
			reserve_init ri native_name
	) com.types

(**
	Initialize the context for local variables renaming
*)
let init com =
	let ri = {
		ri_scope = com.config.pf_scoping.vs_scope;
		ri_reserved = Hashtbl.create 0;
		ri_hoisting = false;
		ri_no_shadowing = false;
		ri_no_catch_var_shadowing = false;
		ri_switch_cases_no_blocks = false;
		ri_reserve_current_top_level_symbol = false;
	} in
	reserve_init ri "this";
	List.iter (fun flag ->
		match flag with
		| VarHoisting ->
			ri.ri_hoisting <- true;
		| NoShadowing ->
			ri.ri_no_shadowing <- true;
		| NoCatchVarShadowing ->
			ri.ri_no_catch_var_shadowing <- true;
		| SwitchCasesNoBlocks ->
			ri.ri_switch_cases_no_blocks <- true;
		| ReserveNames names ->
			List.iter (reserve_init ri) names
		| ReserveAllTopLevelSymbols ->
			reserve_all_types ri com (fun (pack,name) -> if pack = [] then name else List.hd pack)
		| ReserveAllTypesFlat ->
			reserve_all_types ri com Path.flat_path
		| ReserveCurrentTopLevelSymbol -> ri.ri_reserve_current_top_level_symbol <- true
	) com.config.pf_scoping.vs_flags;
	ri

module Bindings = Hashtbl.Make(struct
	type t = int
	let equal (a : int) b = a = b
	let hash id = id
end)

type declaration = {
	var : tvar;
	mutable last_use : int ref;
	mutable overlaps : tvar IntMap.t;
}

type scope = {
	(** Parent scope *)
	parent : scope option;
	(** Child scopes *)
	mutable children : scope list;
	mutable own_vars : declaration list;
	bindings : declaration Bindings.t;
	(** Number of declarations so far. All uses in a loop share its end position. *)
	mutable position : int ref;
	(** Variables declared outside of this scope, but used inside of it *)
	mutable foreign_vars : tvar IntMap.t;
	(** List of variables used in current loop *)
	loop_vars : tvar IntMap.t ref;
	(** Current loops depth *)
	mutable loop_count : int;
}

type rename_context = {
	rc_hoisting : bool;
	rc_no_shadowing : bool;
	rc_no_catch_var_shadowing : bool;
	rc_switch_cases_no_blocks : bool;
	rc_scope : var_scope;
	rc_global_reserved : (string,unit) Hashtbl.t;
	rc_reserved : string option;
	rc_ranges : bool;
}

let create_scope parent =
	let scope = {
		parent = parent;
		children = [];
		own_vars = [];
		bindings = Bindings.create 0;
		position = ref 0;
		foreign_vars = IntMap.empty;
		loop_vars = ref IntMap.empty;
		loop_count = 0;
	} in
	Option.may (fun p -> p.children <- scope :: p.children) parent;
	scope

(**
	Invoked for each `TVar v` texpr_expr
*)
let declare_with_overlaps rc scope v =
	let overlaps =
		if not rc.rc_hoisting || IntMap.is_empty scope.foreign_vars then
			if scope.loop_count = 0 then IntMap.empty
			else !(scope.loop_vars)
		else
			if scope.loop_count = 0 then
				scope.foreign_vars
			else begin
				let overlaps = ref !(scope.loop_vars) in
				IntMap.iter (fun i o ->
					if not (IntMap.mem i !overlaps) then
						overlaps := IntMap.add i o !overlaps
				) scope.foreign_vars;
				!overlaps
			end
	in
	scope.own_vars <- {var = v; last_use = scope.position; overlaps} :: scope.own_vars;
	if scope.loop_count > 0 then
		scope.loop_vars := IntMap.add v.v_id v !(scope.loop_vars)

(**
	Invoked for each `TLocal v` texr_expr
*)
let rec use_with_overlaps rc scope v =
	let rec loop declarations =
		match declarations with
		| [] ->
			if (rc.rc_no_shadowing || rc.rc_hoisting) && not (IntMap.mem v.v_id scope.foreign_vars) then
				scope.foreign_vars <- IntMap.add v.v_id v scope.foreign_vars;
			(match scope.parent with
			| Some parent -> use_with_overlaps rc parent v
			| None -> raise (Failure "Failed to locate variable declaration")
			)
		| d :: _ when d.var == v -> ()
		| d :: rest ->
			(* A previous use already covered all earlier declarations. *)
			if not (IntMap.mem v.v_id d.overlaps) then begin
				d.overlaps <- IntMap.add v.v_id v d.overlaps;
				loop rest
			end
	in
	loop scope.own_vars;
	if scope.loop_count > 0 && not (IntMap.mem v.v_id !(scope.loop_vars)) then
		scope.loop_vars := IntMap.add v.v_id v !(scope.loop_vars)

(* Record the last declaration crossed by each binding, instead of adding it
   to every intervening declaration's overlap set. If an ID is bound more
   than once, fall back to explicit overlaps before changing any names. *)
exception Rebound

let bind scope v =
	let d = {var = v; last_use = scope.position; overlaps = IntMap.empty} in
	Bindings.add scope.bindings v.v_id d;
	d

external prefetch_name : string -> metadata -> unit = "haxe_prefetch_field_expr" [@@noalloc]

let declare_var rc scope v =
	prefetch_name v.v_name [];
	if not rc.rc_ranges then declare_with_overlaps rc scope v else begin
		if Bindings.mem scope.bindings v.v_id then raise Rebound;
		if scope.loop_count = 0 then scope.position <- ref (!(scope.position) + 1)
		else incr scope.position;
		scope.own_vars <- bind scope v :: scope.own_vars
	end

let rec use_var rc scope v =
	if not rc.rc_ranges then use_with_overlaps rc scope v else
	match Bindings.find scope.bindings v.v_id with
	| d ->
		if d.var != v then raise Rebound;
		d.last_use <- scope.position
	| exception Not_found ->
		match scope.parent with
		| None -> raise (Failure "Failed to locate variable declaration")
		| Some parent ->
			ignore (bind scope v);
			scope.foreign_vars <- IntMap.add v.v_id v scope.foreign_vars;
			use_var rc parent v

let collect_loop scope fn =
	if scope.loop_count = 0 then scope.position <- ref !(scope.position);
	scope.loop_count <- scope.loop_count + 1;
	fn();
	scope.loop_count <- scope.loop_count - 1;
	if scope.loop_count < 0 then
		raise (Failure "Unexpected loop count");
	if scope.loop_count = 0 then
		scope.loop_vars := IntMap.empty

(**
	Collect all the variables declared and used in `e` expression.
*)
let rec collect_vars rc scope e =
	match e.eexpr with
	| TVar (v, e_opt) when rc.rc_hoisting || (match e_opt with Some { eexpr = TFunction _ } -> true | _ -> false) ->
		declare_var rc scope v;
		Option.may (collect_vars rc scope) e_opt
	| TVar (v, e_opt) ->
		Option.may (collect_vars rc scope) e_opt;
		declare_var rc scope v
	| TLocal v ->
		use_var rc scope v
	| TFunction fn ->
		let scope = create_scope (Some scope) in
		List.iter (fun (v,_) -> declare_var rc scope v) fn.tf_args;
		List.iter (fun (v,_) -> use_var rc scope v) fn.tf_args;
		collect_ignore_block rc scope fn.tf_expr
	| TTry (try_expr, catches) ->
		collect_vars rc scope try_expr;
		List.iter (fun (v, catch_expr) ->
			let v_expr = mk (TVar (v,None)) t_dynamic v.v_pos in
			let e =
				match catch_expr.eexpr with
				| TBlock exprs -> { catch_expr with eexpr = TBlock (v_expr :: exprs) }
				| _ -> { catch_expr with eexpr = TBlock [v_expr; catch_expr] }
			in
			collect_vars rc scope e;
			if rc.rc_no_catch_var_shadowing then use_var rc scope v;
		) catches
	| TSwitch (target, cases, default_opt) when rc.rc_switch_cases_no_blocks ->
		collect_vars rc scope target;
		List.iter (fun (el,e) ->
			List.iter (collect_vars rc scope) el;
			collect_ignore_block rc scope e
		) cases;
		Option.may (collect_ignore_block rc scope) default_opt
	| TBlock exprs ->
		let scope = if rc.rc_scope = BlockScope then create_scope (Some scope) else scope in
		List.iter (collect_ignore_block rc scope) exprs
	| TWhile (condition, body, flag) ->
		collect_loop scope (fun() ->
			if flag = NormalWhile then
				collect_vars rc scope condition;
			collect_vars rc scope body;
			if flag = DoWhile then
				collect_vars rc scope condition;
		)
	(*
		This only happens for `cross` target, because for real targets all loops are converted to `while` at this point
		Idk if this works correctly.
	*)
	| TFor (v, iterator, body) ->
		collect_loop scope (fun() ->
			if rc.rc_hoisting then
				declare_var rc scope v;
			collect_vars rc scope iterator;
			if not rc.rc_hoisting then
				declare_var rc scope v;
			collect_vars rc scope body
		)
	| _ ->
		iter (collect_vars rc scope) e

(* Blocks directly nested in a block share its scope. *)
and collect_ignore_block rc scope e =
	match e.eexpr with
	| TBlock el -> List.iter (collect_ignore_block rc scope) el
	| _ -> collect_vars rc scope e

let trailing_numbers = Str.regexp "[0-9]+$"

(* Most conflicts use small suffixes. Share just the decimal
   strings, constructing each candidate from its original name. *)
let suffix =
	let digits = Array.init 64 string_of_int in
	fun n -> if n >= 0 && n < Array.length digits then digits.(n) else string_of_int n

(**
	Rename `v` if needed
*)
let maybe_rename_var rc reserved index d =
	let v = d.var in
	let commit name =
		v.v_meta <- (Meta.RealPath,[EConst (String(v.v_name,SDoubleQuotes)),null_pos],null_pos) :: v.v_meta;
		v.v_name <- name
	in
	(* chop escape char for all local variables generated *)
	if is_gen_local v then begin
		let name = String.sub v.v_name 1 (String.length v.v_name - 1) in
		commit ("_g" ^ (Str.replace_first trailing_numbers "" name))
	end;
	let name = ref v.v_name in
	let count = ref 0 in
	let same_name _ o = !name = o.v_name in
	while (
		(match Hashtbl.find_opt reserved !name with Some last -> last > index | None -> false)
		|| Hashtbl.mem rc.rc_global_reserved !name
		|| (not (IntMap.is_empty d.overlaps) && IntMap.exists same_name d.overlaps)
	) do
		incr count;
		name := v.v_name ^ suffix !count;
	done;
	commit !name;
	if rc.rc_no_shadowing || (has_var_flag v VCaptured && rc.rc_hoisting) then Hashtbl.replace reserved v.v_name max_int
	else if !(d.last_use) > index + 1 then Hashtbl.replace reserved v.v_name !(d.last_use)

(**
	Rename variables found in `scope`
*)
let rec rename_vars rc reserved scope =
	(* Foreign bindings are read from their variables after the parent has
	   been renamed, so the name table can be reused for each child. *)
	if scope.own_vars <> [] then begin
		Hashtbl.clear reserved;
		Option.may (fun name -> Hashtbl.add reserved name max_int) rc.rc_reserved;
		IntMap.iter (fun id v ->
			if rc.rc_hoisting || rc.rc_no_shadowing then Hashtbl.replace reserved v.v_name max_int
			else begin
				let last = !((Bindings.find scope.bindings id).last_use) in
				match Hashtbl.find_opt reserved v.v_name with
				| Some n when n >= last -> ()
				| _ -> Hashtbl.replace reserved v.v_name last
			end
		) scope.foreign_vars;
		List.iteri (maybe_rename_var rc reserved) (List.rev scope.own_vars)
	end;
	List.iter (rename_vars rc reserved) scope.children

(**
	Rename local variables in `e` expression if needed.
*)
let run cl_path ri e =
	(try
		let rc = {
			rc_scope = ri.ri_scope;
			rc_hoisting = ri.ri_hoisting;
			rc_no_shadowing = ri.ri_no_shadowing;
			rc_no_catch_var_shadowing = ri.ri_no_catch_var_shadowing;
			rc_switch_cases_no_blocks = ri.ri_switch_cases_no_blocks;
			rc_global_reserved = ri.ri_reserved;
			rc_reserved = (if ri.ri_reserve_current_top_level_symbol then
				match cl_path with s :: _,_ | [],s -> Some s
			else None);
			rc_ranges = true;
		} in
		let collect rc =
			let scope = create_scope None in
			collect_vars rc scope e;
			scope
		in
		let scope = try collect rc with Rebound -> collect { rc with rc_ranges = false } in
		rename_vars rc (Hashtbl.create 0) scope;
	with Failure msg ->
		die ~p:e.epos msg __LOC__
	);
	e

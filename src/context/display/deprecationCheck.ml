open Globals
open Type
open Common
open Ast

type deprecation_context = {
	com        : Common.context;
	class_meta : metadata_entry list;
	field_meta : metadata_entry list;
}

let create_context com = {
	com = com;
	class_meta = [];
	field_meta = [];
}

let warned_positions = Hashtbl.create 0

let warn_deprecation dctx s p_usage =
	let pkey p = (p.pfile,p.pmin) in
	if not (Hashtbl.mem warned_positions (pkey p_usage)) then begin
		Hashtbl.add warned_positions (pkey p_usage) (s,p_usage);
		if not (is_diagnostics dctx.com) then begin
			let options = Warning.from_meta (dctx.class_meta @ dctx.field_meta) in
			dctx.com.warning WDeprecated options s p_usage;
		end
	end

let print_deprecation_message dctx meta s p_usage =
	let s = match meta with
		| _,[EConst(String(s,_)),_],_ -> s
		| _ -> Printf.sprintf "Usage of this %s is deprecated" s
	in
	warn_deprecation dctx s p_usage

let rec check_meta dctx meta s p_usage =
	match meta with
	| [] -> ()
	| ((Meta.Deprecated,_,_) as entry) :: _ ->
		(try print_deprecation_message dctx entry s p_usage with Not_found -> ())
	| _ :: rest -> check_meta dctx rest s p_usage

let check_cf com cf p = check_meta com cf.cf_meta "field" p

let check_class dctx c p = check_meta dctx c.cl_meta "class" p

let check_enum com en p = check_meta com en.e_meta "enum" p

let check_ef com ef p = check_meta com ef.ef_meta "enum field" p

let check_typedef com t p = check_meta com t.t_meta "typedef" p

let check_module_type com mt p = match mt with
	| TClassDecl c -> check_class com c p
	| TEnumDecl en -> check_enum com en p
	| _ -> ()

let iter_sites class_field field cls other e =
	let rec expr e = match e.eexpr with
		| TConst _ | TLocal _ | TIdent _ | TContinue | TBreak ->
			()
		| TField(e1,fa) ->
			expr e1;
			begin match fa with
			| FStatic(c,cf) | FInstance(c,_,cf) | FClosure(Some (c,_),cf) -> class_field c cf e.epos
			| FAnon cf | FClosure(None,cf) -> field cf e.epos
			| FEnum _ -> other e
			| FDynamic _ -> ()
			end
		| TNew(_,_,el) ->
			List.iter expr el;
			other e
		| TTypeExpr (TClassDecl c) | TCast(_,Some (TClassDecl c)) ->
			cls c e.epos
		| TTypeExpr _ | TCast(_,Some _) ->
			other e
		| TMeta((Meta.Deprecated,_,_),e1) ->
			other e;
			expr e1
		| TBlock el ->
			prefetch_block el;
			List.iter expr el
		| _ ->
			Type.iter expr e
	in
	expr e

let check_other_site com e = match e.eexpr with
	| TField(_,FEnum(en,ef)) ->
		check_enum com en e.epos;
		check_ef com ef e.epos
	| TNew(c,_,_) ->
		check_class com c e.epos;
		begin match c.cl_constructor with
			(* The AST doesn't carry the correct overload for TNew, so let's ignore this case... (#8557). *)
			| Some cf when cf.cf_overloads = [] -> check_cf com cf e.epos
			| _ -> ()
		end
	| TTypeExpr mt | TCast(_,Some mt) ->
		check_module_type com mt e.epos
	| TMeta(meta,e1) ->
		print_deprecation_message com meta "field" e1.epos
	| _ ->
		die "" __LOC__

let check_class_field com c cf p =
	check_class com c p;
	check_cf com cf p

let run_on_expr com e =
	iter_sites (check_class_field com) (check_cf com) (check_class com) (check_other_site com) e

(* Keep frequently checked declarations close to their use positions instead
   of walking through the expression and field access on every reuse. *)
let check_site com = function
	| DSClassField(c,cf,p) -> check_class_field com c cf p
	| DSField(cf,p) -> check_cf com cf p
	| DSClass(c,p) -> check_class com c p
	| DSOther e -> check_other_site com e

let run_on_field dctx cf =
	match cf.cf_expr with
	| Some e when not (Meta.has Meta.Deprecated cf.cf_meta) ->
		let dctx = {dctx with field_meta = cf.cf_meta} in
		(* Only index restored bodies. Their expression trees are immutable,
		   but the metadata and constructor overloads have to be checked anew. *)
		begin match cf.cf_saved_expr with
		| Some saved when saved.se_expr == e ->
			begin match saved.se_deprecation_sites with
			| Some sites ->
				Array.iter (check_site dctx) sites
			| None ->
				let sites = DynArray.create () in
				let add site =
					DynArray.add sites site;
					check_site dctx site
				in
				iter_sites
					(fun c cf p -> add (DSClassField(c,cf,p)))
					(fun cf p -> add (DSField(cf,p)))
					(fun c p -> add (DSClass(c,p)))
					(fun e -> add (DSOther e))
					e;
				saved.se_deprecation_sites <- Some (DynArray.to_array sites)
			end
		| _ ->
			run_on_expr dctx e
		end
	| _ ->
		()

let run com =
	let dctx = create_context com in
	List.iter (fun t -> match t with
		| TClassDecl c when not (Meta.has Meta.Deprecated c.cl_meta) ->
			let dctx = {dctx with class_meta = c.cl_meta} in
			if c.cl_module.m_extra.m_processed = 0 then prefetch_field_exprs c;
			(match c.cl_constructor with None -> () | Some cf -> run_on_field dctx cf);
			(match c.cl_init with None -> () | Some e -> run_on_expr dctx e);
			List.iter (run_on_field dctx) c.cl_ordered_statics;
			List.iter (run_on_field dctx) c.cl_ordered_fields;
		| _ ->
			()
	) com.types

let check_is com cl_meta cf_meta name meta p =
	if name = "is" && is_next com && not (Meta.has Meta.Deprecated meta) then
		warn_deprecation {com; class_meta = cl_meta; field_meta = cf_meta} "Using \"is\" as an identifier is deprecated" p

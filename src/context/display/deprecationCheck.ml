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

let[@inline] visit_site (record : texpr -> unit) class_field field cls other expr e = match e.eexpr with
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
		record e;
		List.iter expr el;
		other e
	| TCast(_,Some (TClassDecl c)) ->
		record e;
		cls c e.epos
	| TCast(_,Some _) ->
		record e;
		other e
	| TTypeExpr (TClassDecl c) ->
		cls c e.epos
	| TTypeExpr _ ->
		other e
	| TMeta((Meta.Deprecated,_,_),e1) ->
		other e;
		expr e1
	| TBlock el ->
		record e;
		prefetch_block el;
		List.iter expr el
	| TCall(callee,el) ->
		record e;
		expr callee;
		List.iter expr el
	| TVar(_,Some init) ->
		record e;
		expr init
	| TFor _ | TArrayDecl _ | TObjectDecl _ | TTry _ | TSwitch _ ->
		record e;
		Type.iter expr e
	| _ ->
		Type.iter expr e

let iter_sites record class_field field cls other e =
	let rec expr e = visit_site record class_field field cls other expr e in
	expr e

let iter_plain class_field field cls other e =
	let rec expr e = visit_site ignore class_field field cls other expr e in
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

let check_expr record com e =
	iter_sites record (check_class_field com) (check_cf com) (check_class com) (check_other_site com) e

let run_on_expr com e =
	iter_plain (check_class_field com) (check_cf com) (check_class com) (check_other_site com) e

external prefetch_sites : texpr array -> unit = "haxe_prefetch_js_field" [@@noalloc]

let rec deprecated = function
	| [] -> false
	| (Meta.Deprecated,_,_) :: _ -> true
	| _ :: rest -> deprecated rest

let deprecated_class c = deprecated c.cl_meta
let deprecated_field cf = deprecated cf.cf_meta
let deprecated_enum en = deprecated en.e_meta
let deprecated_enum_field ef = deprecated ef.ef_meta
let deprecated_new c =
	deprecated_class c || match c.cl_constructor with
	| Some cf when cf.cf_overloads = [] -> deprecated_field cf
	| _ -> false

(* A negative result has no effects. On any possible warning, use
   the original traversal for positions, ordering and live callbacks. *)
let may_warn sites =
	Array.exists deprecated_class sites.ds_classes ||
	Array.exists deprecated_field sites.ds_fields ||
	Array.exists deprecated_new sites.ds_new ||
	Array.exists deprecated_enum sites.ds_enums ||
	Array.exists deprecated_enum_field sites.ds_enum_fields ||
	sites.ds_deprecated

(* A position only chooses a scratch slot. Drop a reference only
   on physical identity with a declaration already in this body.
   Collisions or changing positions can only leave extra checks. *)
let targets pos = function
	| x :: (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ as rest) ->
		let seen = Array.make 128 x in
		let add acc y =
			let i = (pos y).pmin land 127 in
			if seen.(i) == y then acc else begin
				seen.(i) <- y;
				y :: acc
			end
		in
		Array.of_list (List.fold_left add [x] rest)
	| l -> Array.of_list l

let add items x = match !items with
	| last :: _ when last == x -> ()
	| _ -> items := x :: !items

let visit_field fresh dctx cf =
	match cf.cf_expr with
	| Some e when not (deprecated cf.cf_meta) ->
		let dctx = {dctx with field_meta = cf.cf_meta} in
		(* Save references, never the answers. Metadata, constructors and
		   overloads may change even if the body itself is unchanged. *)
		begin match cf.cf_saved_expr with
		| Some saved when saved.se_expr == e ->
			begin match saved.se_deprecation_sites with
			| Some sites ->
				if may_warn sites then run_on_expr dctx e
			| None ->
				prefetch_sites saved.se_js_hints;
				let classes = ref [] and fields = ref [] in
				let news = ref [] and enums = ref [] and enum_fields = ref [] in
				let explicit = ref false in
				let other e =
					begin match e.eexpr with
					| TNew(c,_,_) -> add news c
					| TField(_,FEnum(en,ef)) -> add enums en; add enum_fields ef
					| TTypeExpr (TEnumDecl en) | TCast(_,Some (TEnumDecl en)) -> add enums en
					| TTypeExpr (TTypeDecl _ | TAbstractDecl _) | TCast(_,Some (TTypeDecl _ | TAbstractDecl _)) -> ()
					| _ -> explicit := true
					end;
					check_other_site dctx e
				in
				iter_plain
					(fun c cf p -> add classes c; add fields cf; check_class_field dctx c cf p)
					(fun cf p -> add fields cf; check_cf dctx cf p)
					(fun c p -> add classes c; check_class dctx c p)
					other e;
				saved.se_deprecation_sites <- Some {
					ds_classes = targets (fun c -> c.cl_pos) !classes;
					ds_fields = targets (fun cf -> cf.cf_pos) !fields;
					ds_new = Array.of_list !news;
					ds_enums = Array.of_list !enums;
					ds_enum_fields = Array.of_list !enum_fields;
					ds_deprecated = !explicit;
				}
			end
		| _ ->
			fresh dctx e
		end
	| _ ->
		()

let recording_field record finish =
	let fresh dctx e =
		check_expr record dctx e;
		finish e
	in
	visit_field fresh

let plain_field dctx cf = visit_field run_on_expr dctx cf

let[@inline] visit_type run_on_field dctx t = match t with
	| TClassDecl c when not (Meta.has Meta.Deprecated c.cl_meta) ->
		let dctx = {dctx with class_meta = c.cl_meta} in
		if c.cl_module.m_extra.m_processed = 0 then prefetch_field_exprs c;
		(match c.cl_constructor with None -> () | Some cf -> run_on_field dctx cf);
		(match c.cl_init with None -> () | Some e -> run_on_expr dctx e);
		List.iter (run_on_field dctx) c.cl_ordered_statics;
		List.iter (run_on_field dctx) c.cl_ordered_fields;
	| _ ->
		()

let run com =
	let dctx = create_context com in
	List.iter (fun t -> visit_type plain_field dctx t) com.types

let run_recording record finish com =
	let dctx = create_context com in
	let field = recording_field record finish in
	List.iter (fun t -> visit_type field dctx t) com.types

let check_is com cl_meta cf_meta name meta p =
	if name = "is" && is_next com && not (Meta.has Meta.Deprecated meta) then
		warn_deprecation {com; class_meta = cl_meta; field_meta = cf_meta} "Using \"is\" as an identifier is deprecated" p

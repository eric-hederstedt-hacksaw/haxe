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

open StringHelper
open Ast
open Type
open Common
open AnalyzerTexpr
open AnalyzerTypes
open OptimizerTexpr
open Globals

(* File organization:
	* analyzer.ml: The controlling file with all graph-based optimizations
	* analyzerConfig.ml: The general configuration which is used in multiple modules
	* analyzerTexpr.ml: Transformations and query functions on texpr, independent of graph/blocks
	* analyzerTexprTransformer.ml: Translation of texpr to graph/blocks
	* analyzerTypes.ml: Definition of graph, block and the analyzer context
*)

(*
	Ssa changes the expressions of a graph to conform to SSA rules. All variables are assigned to only once
	and SSA-phi expressions are created where necessary.

	The first pass inserts SSA-phi expressions for each variable in the dominance frontier of all its defining
	blocks.

	The second pass then creates and renames variables to ensure SSA property.
*)
module Ssa = struct
	open BasicBlock
	open Graph

	let add_phi bb v =
		let args = List.map (fun _ -> v) bb.bb_incoming in
		BasicBlock.add_phi bb {phi_var = v; phi_type = v.v_type; phi_args = args}

	(* Finish each frontier before processing the definitions it enqueues. *)
	let rec visit_frontier i vi work = function
		| [] -> work
		| y :: rest ->
			let work = if y.bb_phi_visit = i then work else begin
				y.bb_phi_visit <- i;
				if not (in_scope y vi.vi_bb_declare) then work else begin
					add_phi y vi.vi_var;
					if List.memq y vi.vi_writes then work else y :: work
				end
			end in
			visit_frontier i vi work rest

	let rec insert_phis i vi = function
		| [] -> ()
		| x :: work ->
			insert_phis i vi (visit_frontier i vi work x.bb_df)

	let insert_phi ctx =
		Table.iteri (fun i vi ->
			if vi.vi_bb_declare != ctx.graph.g_unreachable then
				insert_phis i vi vi.vi_writes
		) ctx.graph.g_var_infos

	(* Definitions are created in preorder. An earlier definition dominates
	   the current block until we enter the first block after its subtree.
	   Phi inputs are read while visiting their predecessor, too. *)
	let rec reaching_def = function
		| Some r when has_block_flag r.vi_bb_declare.bb_dom_end FlagRenamed ->
			reaching_def r.vi_reaching_def
		| current -> current

	let[@inline] read_var g v use =
		let vi = get_var_info g v in
		let def = reaching_def vi.vi_reaching_def in
		if def != vi.vi_reaching_def then vi.vi_reaching_def <- def;
		match def with
		| Some r ->
			r.vi_ssa_edges <- use :: r.vi_ssa_edges;
			r.vi_var
		| None ->
			vi.vi_ssa_edges <- use :: vi.vi_ssa_edges;
			v

	let[@inline] update_input g edge use v inc =
		if inc.cfg_from != edge.cfg_from then v else
		read_var g v use

	let update_phi g edge =
		let bb = edge.cfg_to in
		let a = bb.bb_phi in
		for i = 0 to a.count - 1 do
			let phi = a.rows.(i) in
			let use = bb,LUPhi i in
			(* Duplicate predecessors still register every use in order. *)
			let args = match phi.phi_args,bb.bb_incoming with
				| [x;y],[a;b] ->
					let x = update_input g edge use x a in
					let y = update_input g edge use y b in
					[x;y]
				| args,edges -> List.map2 (update_input g edge use) args edges
			in
			(get_var_info g phi.phi_var).vi_value <- Some use;
			phi.phi_args <- args
		done

	let rename g =
		let[@inline] write_var v ((bb,_) as use) =
			let vi = get_var_info g v in
			let def = reaching_def vi.vi_reaching_def in
			let v' = alloc_var v.v_kind v.v_name v.v_type v.v_pos in
			let vi' = create_var_info g bb v' in
			v'.v_meta <- v.v_meta;
			if has_var_flag v VCaptured then add_var_flag v' VCaptured;
			add_var_def bb vi';
			vi'.vi_reaching_def <- def;
			vi.vi_reaching_def <- Some vi';
			vi'.vi_value <- Some use;
			vi'.vi_origin <- v;
			v'
		in
		let rename_expr bb luk e =
			let use = bb,luk in
			let rec loop e = match e.eexpr with
				| TLocal v ->
					let v' = read_var g v use in
					if v' == v then e else {e with eexpr = TLocal v'}
				| TVar(v,Some e1) ->
					let e1 = loop e1 in
					let v' = write_var v use in
					{e with eexpr = TVar(v',Some e1)}
				| TBinop(OpAssign,({eexpr = TLocal v} as e1),e2) ->
					let e2 = loop e2 in
					let v' = write_var v use in
					{e with eexpr = TBinop(OpAssign,{e1 with eexpr = TLocal v'},e2)}
				| TCall({eexpr = TConst (TString "phi")},_) ->
					e
				| _ ->
					Type.map_expr_inline loop e
			in
			loop e
		in
		let update = update_phi g in
		iter_dom_tree g (fun bb ->
			add_block_flag bb FlagRenamed;
			let phis = bb.bb_phi in
			for i = 0 to phis.count - 1 do
				let phi = phis.rows.(i) in
				phi.phi_var <- write_var phi.phi_var (bb,LUPhi i)
			done;
			let a = bb.bb_el in
			for i = 0 to a.length - 1 do
				a.data.(i) <- rename_expr bb (LUEl i) a.data.(i)
			done;
			bb.bb_terminator <- terminator_map (fun e -> rename_expr bb LUTerm e) bb.bb_terminator;
			List.iter update bb.bb_outgoing
		)

	let apply ctx =
		Graph.infer_dominance_frontier ctx.graph;
		insert_phi ctx;
		rename ctx.graph
end

(*
	ConstPropagation implements sparse conditional constant propagation. Its lattice consists of
	constants and enum values, but only the former are propagated. Enum values are treated as immutable
	data tuples and allow extracting constants, their index or other enum values.

	Follow CFG edges from the root of the graph and propagate changes to a variable's cell to its
	uses by following the variable's SSA edges.

	A conditional branch edge (CFGCondBranch and CFGCondElse) is only followed if the available information
	suggests that it might be executable. This causes information from dead branches to not be taken into
	account.

	For SSA-phi nodes, only those incoming edges which are considered to be executable are processed.

	The algorithm continues until no further changes occur.
*)
module ConstPropagation = struct
	open Graph
	open BasicBlock

	type t =
		| Top
		| Bottom
		| Null of Type.t
		| Const of tconstant
		| EnumValue of int * t list
		| ModuleType of module_type * Type.t

	let equals lat1 lat2 = match lat1,lat2 with
		| Top,Top | Bottom,Bottom -> true
		| Const ct1,Const ct2 -> ct1 = ct2
		| Null t1,Null t2 -> t1 == t2
		| EnumValue(i1,[]),EnumValue(i2,[]) -> i1 = i2
		| ModuleType(mt1,_),ModuleType (mt2,_) -> mt1 == mt2
		| _ -> false

	let get_cell (cells : t array) v =
		let i = v.v_analyzer_index in
		if i < 0 then Top else cells.(i)

	let transfer_local cells v =
		if (follow v.v_type) == t_dynamic || has_var_flag v VCaptured then
			Bottom
		else
			get_cell cells v

	let propagate g (cells : t array) transfer =
		let input v = try transfer_local cells v with Exit -> Bottom in
		let ssa_work_list = ref [] in
		let cfg_work_list = ref g.g_root.bb_outgoing in
		let add_cfg_edges edges =
			cfg_work_list := List.rev_append edges !cfg_work_list
		in
		let merge transfer acc e =
			if equals acc (transfer e) then acc else Bottom
		in
		let rec collect_inputs acc el edges = match el,edges with
			| e :: el,edge :: edges ->
				collect_inputs (if has_edge_flag edge FlagExecutable then e :: acc else acc) el edges
			| [],[] -> acc
			| _ -> invalid_arg "List.fold_left2"
		in
		let visit_phi transfer bb el =
			(* Evaluate active inputs in reverse incoming-edge order. The
			   common two-way join needs no temporary list. *)
			match el,bb.bb_incoming with
			| [e1;e2],[a;b] ->
				if has_edge_flag b FlagExecutable then
					let v = transfer e2 in
					if has_edge_flag a FlagExecutable then merge transfer v e1 else v
				else if has_edge_flag a FlagExecutable then transfer e1 else Bottom
			| _ ->
				match collect_inputs [] el bb.bb_incoming with
				| [] -> Bottom
				| e :: el -> List.fold_left (merge transfer) (transfer e) el
		in
		let set_lattice_cell v e =
			let i = var_index v in
			let e' = cells.(i) in
			cells.(i) <- e;
			if not (equals e e') then
				let vi = Table.get g.g_var_infos i in
				ssa_work_list := List.rev_append vi.vi_ssa_edges !ssa_work_list
		in
		let visit_assignment bb v e =
			match e.eexpr with
			| TCall({eexpr = TConst (TString "phi")},el) ->
				set_lattice_cell v (visit_phi transfer bb el)
			| _ ->
				if has_block_flag bb FlagExecutable then
					set_lattice_cell v (transfer e)
		in
		let visit_expression bb cond_branch e =
			match e.eexpr with
			| TBinop(OpAssign,{eexpr = TLocal v},e2) | TVar(v,Some e2) ->
				visit_assignment bb v e2;
				false
			| _ when cond_branch ->
				let e1 = transfer e in
				let edges = if e1 == Bottom || e1 == Top then
					bb.bb_outgoing
				else begin
					let rec loop yes maybe also edges = match edges with
						| edge :: edges ->
							begin match edge.cfg_kind with
							| CFGCondBranch e ->
								let e = transfer e in
								if equals e e1 then
									loop (edge :: yes) maybe also edges
								else
									loop yes maybe also edges
							| CFGCondElse ->
								loop yes (edge :: maybe) also edges
							| CFGGoto | CFGFunction | CFGMaybeThrow ->
								loop yes maybe (edge :: also) edges
							end
						| [] ->
							yes,maybe,also
					in
					let yes,maybe,also = loop [] [] [] bb.bb_outgoing in
					match yes,maybe with
						| [],[] -> bb.bb_outgoing
						| [],maybe -> maybe @ also
						| yes,_ -> yes @ also
				end in
				add_cfg_edges edges;
				true
			| _ ->
				false
		in
		let visit_expressions bb =
			for i = 0 to bb.bb_el.length - 1 do
				ignore (visit_expression bb false bb.bb_el.data.(i))
			done;
			match bb.bb_terminator with
			| TermCondBranch e1 ->
				visit_expression bb true e1
			| TermReturnValue(e1,_)
			| TermThrow(e1,_) ->
				visit_expression bb false e1
			| _ ->
				false
		in
		let visit_row bb phi =
			set_lattice_cell phi.phi_var (visit_phi input bb phi.phi_args)
		in
		let visit_phis bb =
			let a = bb.bb_phi in
			for i = 0 to a.count - 1 do visit_row bb a.rows.(i) done
		in
		let rec loop () = match !cfg_work_list,!ssa_work_list with
			| edge :: edges,_ ->
				cfg_work_list := edges;
				if not (has_edge_flag edge FlagExecutable) then begin
					let bb = edge.cfg_to in
					add_edge_flag edge FlagExecutable;
					visit_phis bb;
					(* Every new incoming edge updates the phis. Only the first
					   needs to schedule the block's other expressions and successors. *)
					if not (has_block_flag bb FlagExecutable) || bb == g.g_root then begin
						add_block_flag bb FlagExecutable;
						if not (visit_expressions bb) then add_cfg_edges bb.bb_outgoing
					end
				end;
				loop();
			| [],((bb,luk) :: edges) ->
				ssa_work_list := edges;
				begin match luk with
				| LUPhi i -> visit_row bb (get_phi bb i)
				| LUEl _ | LUTerm -> ignore (visit_expression bb (luk = LUTerm) (get_texpr bb luk))
				end;
				loop()
			| [],[] ->
				()
		in
		loop ()

	let wrap p = function
		| Const ct -> mk (TConst ct) t_dynamic null_pos
		| Null t -> mk (TConst TNull) t p
		| _ -> raise_notrace Exit

	let unwrap e = match e.eexpr with
		| TConst ct -> Const ct
		| _ -> raise_notrace Exit

	let transfer ctx cells =
		(* Only tail positions can return Bottom instead of raising Exit.
		   A failed operand must still abort its enclosing evaluation. *)
		let rec eval outer e =
			match e.eexpr with
			| TConst (TSuper | TThis) ->
				Bottom
			| TConst TNull ->
				Null e.etype
			| TConst ct ->
				Const ct
			| TTypeExpr mt ->
				ModuleType(mt,e.etype)
			| TLocal v ->
				transfer_local cells v
			| TBinop(OpAssign,_,e2) ->
				eval outer e2
			| TBinop(op,e1,e2) ->
				let cl1 = eval false e1 in
				let cl2 = eval false e2 in
				if outer && (cl1 == Bottom || cl1 == Top || cl2 == Bottom || cl2 == Top) then Bottom else
				let e1 = wrap e.epos cl1 in
				let e2 = wrap e.epos cl2 in
				let e = {e with eexpr = TBinop(op,e1,e2)} in
				let e' = optimize_binop e op e1 e2 in
				if e != e' then
					eval outer e'
				else
					unwrap e'
			| TUnop(op,flag,e1) ->
				let cl1 = eval false e1 in
				if outer && (cl1 == Bottom || cl1 == Top) then Bottom else
				let e1 = wrap e.epos cl1 in
				let e = {e with eexpr = TUnop(op,flag,e1)} in
				let e' = optimize_unop e op flag e1 in
				if e != e' then
					eval outer e'
				else
					unwrap e'
			| TField(_,FEnum(_,ef)) ->
				EnumValue(ef.ef_index,[])
			| TCall({eexpr = TField(_,FEnum(_,ef))},el) ->
				let cll = List.map root el in
				EnumValue(ef.ef_index,cll)
			| TEnumParameter(e1,_,i) ->
				begin match eval false e1 with
					| EnumValue(_,el) -> (try List.nth el i with Failure _ -> raise_notrace Exit)
					| _ -> raise_notrace Exit
				end;
			| TEnumIndex e1 ->
				begin match eval false e1 with
					| EnumValue(i,_) -> Const (TInt (Int32.of_int i))
					| _ -> raise_notrace Exit
				end;
			| TCall ({ eexpr = TField (_,FStatic({cl_path=[],"Type"} as c,({cf_name="enumIndex"} as cf)))},[e1]) when ctx.com.platform = Eval ->
				begin match follow e1.etype,eval false e1 with
					| TEnum _,EnumValue(i,_) -> Const (TInt (Int32.of_int i))
					| _,e1 ->
						begin match Inline.api_inline2 ctx.com c cf.cf_name [wrap e.epos e1] e.epos with
							| None -> raise_notrace Exit
							| Some e -> eval outer e
						end
				end
			| TCall ({ eexpr = TField (_,FStatic(c,cf))},el) ->
				let el = List.map eval_arg el in
				let el = List.map (wrap e.epos) el in
				begin match Inline.api_inline2 ctx.com c cf.cf_name el e.epos with
					| None -> raise_notrace Exit
					| Some e -> eval outer e
				end
			| TParenthesis e1 | TMeta(_,e1) | TCast(e1,None) ->
				eval outer e1
			| _ ->
				let enum_index e1 =
					match follow e1.etype,eval false e1 with
						| TEnum _,EnumValue(i,_) -> Const (TInt (Int32.of_int i))
						| _ -> raise_notrace Exit
				in
				begin match ctx.com.platform,e.eexpr with
					| Js,TArray(e1,{eexpr = TConst(TInt i)}) when Int32.to_int i = 1 && Define.defined ctx.com.defines Define.JsEnumsAsArrays -> enum_index e1
					| Js,TField(e1,FDynamic "_hx_index") when not (Define.defined ctx.com.defines Define.JsEnumsAsArrays) -> enum_index e1
					| Cpp,TCall({eexpr = TField(e1,FDynamic "__Index")},[]) -> enum_index e1
					| Neko,TField(e1,FDynamic "index") -> enum_index e1
					| _ -> if outer then Bottom else raise_notrace Exit
				end
		and eval_arg e = eval false e
		and root e = try eval true e with Exit -> Bottom
		in
		root

	let commit ctx cells =
		let inline fallback e v = match get_cell cells v with
			| Top | Bottom | EnumValue _ | Null _ ->
				fallback e
			| Const ct ->
				let e' = Texpr.type_constant ctx.com.basic (tconst_to_const ct) e.epos in
				if type_change_ok ctx.com e'.etype e.etype then e' else fallback e
			| ModuleType(mt,t) ->
				if type_change_ok ctx.com t e.etype then mk (TTypeExpr mt) t e.epos else fallback e
		in
		let is_special_var v = has_var_flag v VCaptured || ExtType.has_variable_semantics v.v_type in
		let rec commit e = match e.eexpr with
			| TLocal v when not (is_special_var v) ->
				inline (fun e -> e) e v
			| TBinop((OpAssign | OpAssignOp _ as op),({eexpr = TLocal v} as e1),e2) ->
				let e2' = if has_side_effect e2 then commit e2 else inline commit e2 v in
				if e2' == e2 then e else {e with eexpr = TBinop(op,e1,e2')}
			| TVar(v,Some e1) when not (has_side_effect e1) ->
				let e1' = inline commit e1 v in
				if e1' == e1 then e else {e with eexpr = TVar(v,Some e1')}
			| _ ->
				Type.map_expr_inline commit e
		in
		Graph.iter_dom_tree ctx.graph (fun bb ->
			if not (has_block_flag bb FlagExecutable) then bb.bb_dominator <- ctx.graph.Graph.g_unreachable;
			ExprArray.map_in_place commit bb.bb_el;
			bb.bb_terminator <- terminator_map commit bb.bb_terminator;
		)

	let apply ctx =
		let cells = Array.make (Table.length ctx.graph.g_var_infos) Top in
		propagate ctx.graph cells (transfer ctx cells);
		commit ctx cells
end

(*
	Propagates local variables to other local variables.

	Respects scopes on targets where it matters (all except JS).
*)
module CopyPropagation = struct
	open BasicBlock
	open Graph

	type t =
		| NoCopy
		| Local of tvar
		| This of Type.t

	let local v = if has_var_flag v VCaptured then NoCopy else Local v

	let rec source e = match e.eexpr with
		| TLocal v -> local v
		| TConst TThis -> This e.etype
		| TParenthesis e1 | TMeta(_,e1) | TCast(e1,None) -> source e1
		| _ -> NoCopy

	(* Every incoming edge participates. A phi is a copy if all inputs
	   name the same source. Keep the last input, as for constant propagation. *)
	let phi_source source bb el =
		let merge acc e _ = match acc,source e with
			| Local v,(Local v' as copy) when v.v_id = v'.v_id -> copy
			| This t,(This t' as copy) when t == t' -> copy
			| _ -> NoCopy
		in
		match el,bb.bb_incoming with
		| e :: el,_ :: edges -> List.fold_left2 merge (source e) el edges
		| [],[] -> NoCopy
		| _ -> invalid_arg "List.fold_left2"

	(* Copy sources don't depend on other cells. Collect them directly from
	   SSA definitions, without scheduling or revisiting uses. *)
	let collect g cells =
		(* Only blocks reading a copy can change at commit. Constant propagation
		   may remove reads but never introduces new ones. Phis aren't rewritten. *)
		let has_uses = ref false in
		let mark_use (bb,luk) = match luk with
			| LUPhi _ -> ()
			| LUEl _ | LUTerm ->
				has_uses := true;
				add_block_flag bb FlagCopyPropagation
		in
		let set_copy v copy =
			let i = var_index v in
			cells.(i) <- copy;
			if copy != NoCopy then
				List.iter mark_use (Table.get g.g_var_infos i).vi_ssa_edges
		in
		iter_dom_tree g (fun bb ->
			List.iter (fun edge -> add_edge_flag edge FlagCopyPropagation) bb.bb_incoming;
			let visit e = match e.eexpr with
				| TBinop(OpAssign,{eexpr = TLocal v},e2) | TVar(v,Some e2) ->
					let copy = match e2.eexpr with
						| TCall({eexpr = TConst (TString "phi")},el) -> phi_source source bb el
						| _ -> source e2
					in
					set_copy v copy
				| _ -> ()
			in
			let a = bb.bb_phi in
			for i = 0 to a.count - 1 do
				let phi = a.rows.(i) in
				set_copy phi.phi_var (phi_source local bb phi.phi_args)
			done;
			ExprArray.iter visit bb.bb_el;
			terminator_iter visit bb.bb_terminator
		);
		!has_uses

	let commit ctx cells =
		let leave i e =
			cells.(i) <- NoCopy;
			e
		in
		let commit_block bb =
			let rec commit e = match e.eexpr with
				| TLocal v when not (has_var_flag v VCaptured) ->
					begin try
						let i = var_index v in
						match cells.(i) with
						| Local v' ->
							if not (type_change_ok ctx.com v'.v_type v.v_type) then leave i e else
							let v'' = get_var_origin ctx.graph v' in
							(* Reconstructing the AST can merge multiple SSA variables back
							   into one. Only propagate a local with a single write in scope. *)
							begin match (get_var_info ctx.graph v'').vi_writes with
								| [bb'] when in_scope bb bb' -> commit {e with eexpr = TLocal v'}
								| _ -> leave i e
							end
						| This t ->
							if type_change_ok ctx.com t v.v_type then mk (TConst TThis) t e.epos else leave i e
						| NoCopy ->
							e
					with Not_found ->
						e
					end
				| TBinop((OpAssign | OpAssignOp _ as op),({eexpr = TLocal _} as e1),e2) ->
					let e2' = commit e2 in
					if e2' == e2 then e else {e with eexpr = TBinop(op,e1,e2')}
				| _ ->
					Type.map_expr commit e
			in
			ExprArray.map_in_place commit bb.bb_el;
			bb.bb_terminator <- terminator_map commit bb.bb_terminator
		in
		Graph.iter_dom_tree ctx.graph (fun bb ->
			if has_block_flag bb FlagCopyPropagation then commit_block bb
		)

	let apply ctx =
		let cells = Array.make (Table.length ctx.graph.g_var_infos) NoCopy in
		if collect ctx.graph cells then commit ctx cells
end

(*
	LocalDce implements a mark & sweep dead code elimination. The mark phase follows the CFG edges of the graphs to find
	variable usages and marks variables accordingly. If ConstPropagation was run before, only CFG edges which are
	considered executable are processed.

	If a variable is marked as used, its reaching definition is recursively marked as used too. Furthermore its
	value is processed as an expression.

	The sweep phase removes all variable declarations and assignments of unused variables, keeping only the assigned
	expression in case of side-effects.
*)
module LocalDce = struct
	open BasicBlock
	open Graph
	open AnalyzerConfig

	let rec has_side_effect e =
		match e.eexpr with
		| TConst _ | TLocal _ | TTypeExpr _ | TFunction _ | TIdent _ -> false
		| TCall ({ eexpr = TField(_,FStatic({ cl_path = ([],"Std") },{ cf_name = "string" })) },_)
		| TCall ({eexpr = TField(_,FEnum _)},_) -> Type.check_expr has_side_effect e
		| TCall ({eexpr = TConst (TString ("phi" | "fun"))},_) -> false
		| TCall({eexpr = TField(e1,fa)},el) when PurityState.is_pure_field_access fa ->
			has_side_effect e1 || List.exists has_side_effect el
		| TField(e1,fa) -> PurityState.is_explicitly_impure fa || has_side_effect e1
		| TNew _ | TCall _ | TBinop ((OpAssignOp _ | OpAssign),_,_) | TUnop ((Increment|Decrement),_,_) -> true
		| TReturn _ | TBreak | TContinue | TThrow _ | TCast (_,Some _) | TFor _ -> true
		| TArray _ | TEnumParameter _ | TEnumIndex _ | TCast (_,None) | TBinop _ | TUnop _ | TParenthesis _ | TMeta _ | TWhile _
		| TIf _ | TTry _ | TSwitch _ | TArrayDecl _ | TBlock _ | TObjectDecl _ | TVar _ -> Type.check_expr has_side_effect e

	let rec apply ctx =
		let is_used v =
			has_var_flag v VAnalyzed
		in
		let keep v =
			is_used v || ((match v.v_kind with VUser _ | VInlined -> true | _ -> false) && not ctx.config.local_dce) || ExtType.has_reference_semantics v.v_type || has_var_flag v VCaptured || Meta.has Meta.This v.v_meta
		in
		let rec use v =
			if not (is_used v) then begin
				add_var_flag v VAnalyzed;
				let vi = get_var_info ctx.graph v in
				begin match vi.vi_value with
					| None -> ()
					| Some (bb,LUPhi i) ->
						(try List.iter use (get_phi bb i).phi_args with Not_found -> ())
					| Some loc -> (try expr (get_var_value loc) with Not_found -> ())
				end;
				begin match vi.vi_reaching_def with
					| None ->
						(* We don't want to fully recurse for the origin variable because we don't care about its
						   reaching definition (issue #10972). Simply marking it as being used should be sufficient. *)
						let v' = vi.vi_origin in
						if not (is_used v') then
							add_var_flag v' VAnalyzed
					| Some vi ->
						use vi.vi_var;
				end
			end
		and expr e = match e.eexpr with
			| TLocal v ->
				use v;
			| TBinop(OpAssign,{eexpr = TLocal v},e1) | TVar(v,Some e1) ->
				if has_side_effect e1 || keep v then expr e1
				else ()
			| _ ->
				Type.iter_inline expr e
		in
		let rec mark bb =
			add_block_flag bb FlagDce;
			ExprArray.iter expr bb.bb_el;
			let a = bb.bb_phi in
			for i = 0 to a.count - 1 do
				let phi = a.rows.(i) in
				if keep phi.phi_var then List.iter use phi.phi_args
			done;
			terminator_iter expr bb.bb_terminator;
			List.iter (fun edge ->
				if not (has_edge_flag edge FlagDce) then begin
					add_edge_flag edge FlagDce;
					if not ctx.config.const_propagation || has_edge_flag edge FlagExecutable then
						mark edge.cfg_to;
				end
			) bb.bb_outgoing
		in
		mark ctx.graph.g_root;
		(* On fully lowered graphs there are no declarations or local
		   assignments below the roots, even after propagation. *)
		let rec sweep e = match e.eexpr with
			| TBinop(OpAssign,{eexpr = TLocal v},e2) | TVar(v,Some e2) when not (keep v) ->
				if has_side_effect e2 then
					e2
				else
					mk (TConst TNull) e.etype e.epos
			| TVar(v,None) when not (keep v) ->
				mk (TConst TNull) e.etype e.epos
			| _ ->
				if ctx.deep_sweep then Type.map_expr_inline sweep e else e
		in
		Graph.iter_dom_tree ctx.graph (fun bb ->
			if has_block_flag bb FlagDce then begin
				ExprArray.map_in_place sweep bb.bb_el;
				bb.bb_terminator <- terminator_map sweep bb.bb_terminator;
			end
		)
end

module Debug = struct
	open BasicBlock
	open Graph

	type node_info =
		| NIExpr
		| NIVars
		| NIPhi
		| NILoopGroups
		| NIScopes

	let s_var v = Printf.sprintf "%s<%i>" v.v_name v.v_id

	let phi_exprs bb =
		List.init bb.bb_phi.count (fun i -> phi_expr bb bb.bb_phi.rows.(i))

	let s_exprs n get =
		if n = 0 then "" else
		let lines = Array.init n (fun i -> s_expr_pretty (get i)) in
		"\n" ^ String.concat "\n" (Array.to_list lines)

	let dot_debug_node g ch nil bb =
		let s = Printf.sprintf "(%i)" bb.bb_id in
		let s = List.fold_left (fun s ni -> s ^ match ni with
			| NIExpr -> s_exprs bb.bb_el.length (fun i -> bb.bb_el.data.(i))
			| NIPhi -> s_exprs bb.bb_phi.count (fun i -> phi_expr bb bb.bb_phi.rows.(i))
			| NIVars -> if bb.bb_var_writes = [] then "" else "\n" ^ String.concat ", " (List.map (fun v -> s_var v) bb.bb_var_writes)
			| NILoopGroups -> if bb.bb_loop_groups = [] then "" else "\nLoops: " ^ (String.concat ", " (List.map string_of_int bb.bb_loop_groups))
			| NIScopes -> if bb.bb_scopes = [] then "" else "\nScopes: " ^ (String.concat ", " (List.map string_of_int bb.bb_scopes))
		) s nil in
		let s_kind = match bb.bb_kind with
			| BKRoot -> "<root>\n"
			| BKFunctionBegin _ -> "<function-begin>\n"
			| BKFunctionEnd -> "<function-end>\n"
			| BKLoopHead -> "<loop-head>\n"
			| BKCatch v -> Printf.sprintf "<catch %s<%i>>" v.v_name v.v_id
			| BKException -> "<exc>"
			| _ -> ""
		in
		Printf.fprintf ch "n%i [shape=box,label=\"%s%s\"];\n" bb.bb_id s_kind (s_escape s)

	let dot_debug_cfg_edge ch edge =
		let label = match edge.cfg_kind with
			| CFGGoto -> "goto"
			| CFGFunction -> "function"
			| CFGMaybeThrow -> "throw?"
			| CFGCondBranch _ -> "branch"
			| CFGCondElse -> "else"
		in
		let s_edge_flag = function
			| FlagExecutable -> "exe"
			| FlagDce -> "dce"
			| FlagCopyPropagation -> "copy"
			| FlagRenamed -> "ssa"
			| FlagClosed -> "closed"
		in
		let flags = List.filter (has_edge_flag edge) [FlagDce;FlagCopyPropagation;FlagExecutable] in
		let label = label ^ match flags with
			| [] -> ""
			| _ -> Printf.sprintf " [%s]" (String.concat ", " (List.map s_edge_flag flags))
		in
		Printf.fprintf ch "n%i -> n%i[label=\"%s\"];\n" edge.cfg_from.bb_id edge.cfg_to.bb_id (s_escape label)

	let dot_debug_syntax_edge ch bb se =
		let edge bb' label =
			Printf.fprintf ch "n%i -> n%i[style=\"dashed\",color=\"gray\",label=\"%s\"];\n" bb.bb_id bb'.bb_id label;
		in
		match se with
		| SESubBlock(bb_sub,bb_next) ->
			edge bb_sub "sub";
			edge bb_next "next";
		| SEIfThen(bb_then,bb_next,_) ->
			edge bb_then "then";
			edge bb_next "next"
		| SEIfThenElse(bb_then,bb_else,bb_next,_,_) ->
			edge bb_then "then";
			edge bb_else "else";
			edge bb_next "next";
		| SEWhile(bb_body,bb_next,_) ->
			edge bb_body "loop-body";
			edge bb_next "next";
		| SEMerge bb_next ->
			edge bb_next "merge"
		| SESwitch(bbl,bo,bb_next,_) ->
			List.iter (fun (el,bb) -> edge bb ("case " ^ (String.concat " | " (List.map s_expr_pretty el)))) bbl;
			(match bo with None -> () | Some bb -> edge bb "default");
			edge bb_next "next";
		| SETry(bb_try,_,bbl,bb_next,_) ->
			edge bb_try "try";
			List.iter (fun (_,bb_catch) -> edge bb_catch "catch") bbl;
			edge bb_next "next";
		| SENone ->
			()

	let htmlescape s =
		let s = String.concat "&amp;" (ExtString.String.nsplit s "&") in
		let s = String.concat "&lt;" (ExtString.String.nsplit s "<") in
		let s = String.concat "&gt;" (ExtString.String.nsplit s ">") in
		s

	let generate_cfg_ssa ch g =
		Printf.fprintf ch "\tnode [shape=plaintext];\n";
		let expr_name luk = Printf.sprintf "e%s" (match luk with | LUPhi i -> Printf.sprintf "p%i" i | LUEl i -> Printf.sprintf "%i" i | LUTerm -> "t") in
		List.iter (fun bb ->
			Printf.fprintf ch "n%i[label=<<table BORDER=\"0\" CELLBORDER=\"1\" CELLSPACING=\"0\">\n\t<tr><td port=\"in\" bgcolor=\"lightgray\">(%i) %s</td></tr>\n" bb.bb_id bb.bb_id (BasicBlock.s_block_kind bb.bb_kind);
			let s_expr luk e =
				Printf.fprintf ch "\t<tr><td port=\"%s\" align=\"left\">%s</td></tr>\n" (expr_name luk) (s_escape (htmlescape (s_expr_pretty e)))
			in
			List.iteri (fun i e -> s_expr (LUPhi i) e) (phi_exprs bb);
			List.iteri (fun i e -> s_expr (LUEl i) e) (ExprArray.to_list bb.bb_el);
			Printf.fprintf ch "\t<tr><td port=\"out\"></td></tr>\n</table>>];\n";
		) g.g_nodes;
		Graph.iter_edges g (fun edge ->
			Printf.fprintf ch "n%i:out -> n%i:in[label=\"%s\"];\n" edge.cfg_from.bb_id edge.cfg_to.bb_id (BasicBlock.s_cfg_edge_kind edge.cfg_kind)
		);
		Table.iter (fun vi ->
			begin try
				let (bb,luk) = match vi.vi_value with None -> raise Not_found | Some i -> i in
				let n1 = Printf.sprintf "n%i:%s" bb.bb_id (expr_name luk) in
				List.iter (fun (bb',luk') ->
					if bb != bb' then begin (* intra-node edges look stupid in dot *)
						let n2 = Printf.sprintf "n%i:%s" bb'.bb_id (expr_name luk') in
						Printf.fprintf ch "%s -> %s[color=lightblue,constraint=false];\n" n1 n2;
					end
				) vi.vi_ssa_edges;
			with Not_found ->
				()
			end
		) g.g_var_infos

	let get_dump_path ctx c cf =
		(dump_path ctx.com) :: [platform_name_macro ctx.com] @ (fst c.cl_path) @ [Printf.sprintf "%s.%s" (snd c.cl_path) cf.cf_name]

	let dot_debug ctx c cf =
		let g = ctx.graph in
		let start_graph ?(graph_config=[]) suffix =
			let ch = Path.create_file false suffix [] (get_dump_path ctx c cf) in
			Printf.fprintf ch "digraph graphname {\n";
			List.iter (fun s -> Printf.fprintf ch "%s;\n" s) graph_config;
			ch,(fun () ->
				Printf.fprintf ch "}\n";
				close_out ch
			)
		in
		let ch,f = start_graph "-cfg.dot" in
		List.iter (fun bb -> dot_debug_node g ch [NILoopGroups;NIScopes;NIPhi;NIExpr] bb) g.g_nodes;
		Graph.iter_edges g (dot_debug_cfg_edge ch);
		f();
		let ch,f = start_graph "-cfg-ssa.dot" in
		generate_cfg_ssa ch g;
		f();
		let ch,f = start_graph "-dj.dot" in
		List.iter (fun bb ->
			dot_debug_node g ch [] bb;
			List.iter (fun einc ->
				let bb' = einc.cfg_from in
				let style = if bb' == bb.bb_dominator then "solid" else "dashed" in
				Printf.fprintf ch "n%i -> n%i[style=\"%s\"];\n" bb'.bb_id bb.bb_id style;
			) bb.bb_incoming;
		) g.g_nodes;
		f();
		let ch,f = start_graph "-df.dot" in
		List.iter (fun bb ->
			dot_debug_node g ch [NIVars] bb;
			List.iter (fun bb' -> Printf.fprintf ch "n%i -> n%i;\n" bb.bb_id bb'.bb_id) bb.bb_df;
		) g.g_nodes;
		f();
		let ch,f = start_graph "-dom.dot" in
		List.iter (fun bb ->
			dot_debug_node g ch [NIVars] bb;
			Graph.iter_dom_children bb (fun bb' -> Printf.fprintf ch "n%i -> n%i;\n" bb.bb_id bb'.bb_id);
		) g.g_nodes;
		f();
		let ch,f = start_graph "-syntax.dot" in
		List.iter (fun bb ->
			dot_debug_node g ch [NIExpr] bb;
			dot_debug_syntax_edge ch bb bb.bb_syntax_edge
		) g.g_nodes;
		f();
		let ch,f = start_graph "-ssa-edges.dot" in
		let nodes = ref PMap.empty in
		let node_name bb luk = Printf.sprintf "e%i_%s" bb.bb_id (match luk with LUPhi i -> Printf.sprintf "phi_%i" i | LUEl i -> Printf.sprintf "el%i" i | LUTerm -> "term") in
		let node_name2 bb luk =
			let n = node_name bb luk in
			nodes := PMap.add n true !nodes;
			n
		in
		Table.iter (fun vi ->
			begin try
				let (bb,luk) = match vi.vi_value with None -> raise Not_found | Some i -> i in
				let n1 = node_name2 bb luk in
				List.iter (fun (bb',luk') ->
					let n2 = node_name2 bb' luk' in
					Printf.fprintf ch "%s -> %s;\n" n1 n2
				) vi.vi_ssa_edges
			with Not_found ->
				()
			end
		) g.g_var_infos;
		List.iter (fun bb ->
			let f luk acc e =
				let n = node_name bb luk in
				if PMap.mem n !nodes then
					(n,s_expr_pretty e) :: acc
				else
					acc
			in
			let _,active_nodes = List.fold_left (fun (i,acc) e -> (i + 1),f (LUPhi i) acc e) (0,[]) (phi_exprs bb) in
			let _,active_nodes = List.fold_left (fun (i,acc) e -> (i + 1),f (LUEl i) acc e) (0,active_nodes) (ExprArray.to_list bb.bb_el) in
			if active_nodes <> [] then begin
				Printf.fprintf ch "subgraph cluster_%i {\n" bb.bb_id;
				Printf.fprintf ch "label=%i;\n" bb.bb_id;
				Printf.fprintf ch "style=filled;\n";
				Printf.fprintf ch "color=lightblue;\n";
				List.iter (fun (n,s) ->
					Printf.fprintf ch "%s[shape=box,label=\"%s\"];\n" n (s_escape s)
				) active_nodes;
				Printf.fprintf ch "}\n";
			end;
		) g.g_nodes;
		f()
end

module Run = struct
	open AnalyzerConfig
	open Graph

	let field_identifier config c name =
		if !Timer.measure_times && config.detail_times = 2 then
			s_type_path c.cl_path ^ "." ^ name
		else
			""

	let create_analyzer_context com config identifier e =
		let g = Graph.create e.etype e.epos in
		let ctx = {
			com = com;
			config = config;
			graph = g;
			(* For CPP we want to use variable names which are "probably" not used by users in order to
			   avoid problems with the debugger, see https://github.com/HaxeFoundation/hxcpp/issues/365 *)
			temp_var_name = (match com.platform with Cpp -> "_hx_tmp" | _ -> "tmp");
			identifier = identifier;
			entry = g.g_unreachable;
			has_unbound = false;
			deep_sweep = true;
			loop_counter = 0;
			loop_stack = [];
			debug_exprs = [];
			name_stack = [];
			did_optimize = false;
		} in
		ctx

	let add_debug_expr ctx s e =
		ctx.debug_exprs <- (s,e) :: ctx.debug_exprs

	let there actx e =
		if actx.com.debug then add_debug_expr actx "initial" e;
		let e = time_pass actx ["->";"filter-apply"] (TexprFilter.apply actx.com) e in
		if actx.com.debug then add_debug_expr actx "after filter-apply" e;
		let tf,t,is_real_function = match e.eexpr with
			| TFunction tf ->
				tf,e.etype,true
			| _ ->
				(* Wrap expression in a function so we don't have to treat it as a special case throughout. *)
				let t = e.etype in
				let e = mk (TReturn (Some e)) t_dynamic e.epos in
				let tf = { tf_args = []; tf_type = t; tf_expr = e; } in
				tf,tfun [] t,false
		in
		time_pass actx ["->";"from-texpr"] (AnalyzerTexprTransformer.from_tfunction actx tf t) e.epos;
		is_real_function

	let back_again actx is_real_function =
		let vars = if actx.config.fusion then Fusion.make_vars (Table.length actx.graph.g_var_infos) 8 else [||] in
		(* Keep usage inference separate when timing individual passes. *)
		let counts = if !Timer.measure_times then [||] else vars in
		let e = time_pass actx ["<-";"to-texpr"] (AnalyzerTexprTransformer.to_texpr counts) actx in
		if actx.com.debug then add_debug_expr actx "after to-texpr" e;
		Table.iter (fun vi ->
			vi.vi_var.v_analyzer_index <- vi.vi_old_index;
		) actx.graph.g_var_infos;
		let e = if actx.config.fusion then time_pass actx ["<-";"fusion"] (Fusion.apply actx vars) e else e in
		if actx.com.debug then add_debug_expr actx "after fusion" e;
		let e = time_pass actx ["<-";"cleanup"] (Cleanup.apply actx.com) e in
		if actx.com.debug then add_debug_expr actx "after cleanup" e;
		let e = if is_real_function then
			e
		else begin
			(* Get rid of the wrapping function and its return expressions. *)
			match e.eexpr with
			| TFunction tf ->
				let get_t t = if ExtType.is_void t then tf.tf_type else t in
				let rec loop e = match e.eexpr with
					| TBlock [e1] ->
						loop e1
					(* If there's a complex expression, keep the function and generate a call to it. *)
					| TBlock _ | TIf _ | TSwitch _ | TTry _ when actx.com.platform = Cpp || actx.com.platform = Hl ->
						raise Exit
					(* Remove generated return *)
					| TReturn (Some e) ->
						e
					| TBlock el ->
						begin match List.rev el with
						| e1 :: el ->
							let e1 = loop e1 in
							let e = {e with eexpr = TBlock (List.rev (e1 :: el))} in
							e
						| [] ->
							e
						end
					| TIf(e1,e2,Some e3) ->
						let e2 = loop e2 in
						let e3 = loop e3 in
						{e with eexpr = TIf(e1,e2,Some e3); etype = get_t e.etype}
					| TSwitch(e1,cases,edef) ->
						let cases = List.map (fun (el,e) -> el,loop e) cases in
						let edef = Option.map loop edef in
						{e with eexpr = TSwitch(e1,cases,edef); etype = get_t e.etype}
					| TTry(e1,catches) ->
						let e1 = loop e1 in
						let catches = List.map (fun (v,e) -> v,loop e) catches in
						{e with eexpr = TTry(e1,catches); etype = get_t e.etype}
					| TMeta(m,e1) ->
						{e with eexpr = TMeta(m,loop e1)}
					| TParenthesis e1 ->
						{e with eexpr = TParenthesis (loop e1)}
					| _ ->
						e
				in
				(try loop tf.tf_expr with Exit -> mk (TCall(e,[])) tf.tf_type e.epos)
			| _ ->
				die "" __LOC__
		end in
		e

	let analyze_graph actx is_real_function =
		time_pass actx ["->";"idom"] Graph.infer_immediate_dominators actx.graph;
		time_pass actx ["->";"infer_scopes"] Graph.infer_scopes actx.graph;
		time_pass actx ["->";"var writes"] Graph.infer_var_writes actx.graph;
		if actx.com.debug then Graph.check_integrity actx.graph;
		if actx.config.optimize && not actx.has_unbound then begin
			actx.did_optimize <- true;
			time_pass actx ["optimize";"ssa-apply"] Ssa.apply actx;
			if actx.config.const_propagation then time_pass actx ["optimize";"const-propagation"] ConstPropagation.apply actx;
			if actx.config.copy_propagation then time_pass actx ["optimize";"copy-propagation"] CopyPropagation.apply actx;
			time_pass actx ["optimize";"local-dce"] LocalDce.apply actx;
		end;
		back_again actx is_real_function

	let run_on_expr actx e =
		let is_real_function = there actx e in
		(* A leaf initializer returned unchanged by the synthetic function has
		   no variables or control flow to analyze. Lower it first to preserve
		   type checks and block IDs, and keep the full passes for diagnostics. *)
		match e.eexpr,actx.entry.bb_terminator with
		| (TConst _ | TTypeExpr _ | TField({eexpr = TTypeExpr _},(FEnum _ | FStatic _))),TermReturnValue(value,_)
			when value == e && actx.config.debug_kind = DebugNone && not !Timer.measure_times ->
			e
		| _ ->
			analyze_graph actx is_real_function

	let reduce_control_flow com =
		let rec loop e = match e.eexpr with
			| TConst _ | TLocal _ | TTypeExpr _ | TIdent _ | TBreak | TContinue -> e
			| _ -> Optimizer.reduce_control_flow com (Type.map_expr_inline loop e)
		in
		loop

	let run_on_field com config c cf = match cf.cf_expr with
		| Some e when not (is_ignored cf.cf_meta) && not (Typecore.is_removable_field com cf) && not (has_class_field_flag cf CfPostProcessed) ->
			let config = update_config_from_meta com config cf.cf_meta in
			let actx = create_analyzer_context com config (field_identifier config c cf.cf_name) e in
			let debug() =
				print_endline (Printf.sprintf "While analyzing %s.%s" (s_type_path c.cl_path) cf.cf_name);
				List.iter (fun (s,e) ->
					print_endline (Printf.sprintf "<%s>" s);
					print_endline (Type.s_expr_pretty true "" false (s_type (print_context())) e);
					print_endline (Printf.sprintf "</%s>" s);
				) (List.rev actx.debug_exprs);
				Debug.dot_debug actx c cf;
				print_endline (Printf.sprintf "dot graph written to %s" (String.concat "/" (Debug.get_dump_path actx c cf)));
			in
			let maybe_debug () = match config.debug_kind with
				| DebugNone -> ()
				| DebugDot -> Debug.dot_debug actx c cf;
				| DebugFull -> debug()
			in
			let e = try
				run_on_expr actx e
			with
			| Error.Error _ | Abort _ | Sys.Break as exc ->
				maybe_debug();
				raise exc
			| exc ->
				debug();
				raise exc
			in
			let e = reduce_control_flow com e in
			maybe_debug();
			cf.cf_expr <- Some e;
		| _ -> ()

	let run_on_field com config c cf =
		run_on_field com config c cf;
		List.iter (run_on_field com config c) cf.cf_overloads

	let run_on_class com config c =
		prefetch_field_exprs c;
		let config = update_config_from_meta com config c.cl_meta in
		let process_field stat cf = match cf.cf_kind with
			| Var _ when not stat -> ()
			| _ -> run_on_field com config c cf
		in
		List.iter (process_field false) c.cl_ordered_fields;
		List.iter (process_field true) c.cl_ordered_statics;
		begin match c.cl_constructor with
			| None -> ()
			| Some f -> process_field false f;
		end;
		begin match c.cl_init with
			| None ->
				()
			| Some e ->
				let tf = { tf_args = []; tf_type = e.etype; tf_expr = e; } in
				let e = mk (TFunction tf) (tfun [] e.etype) e.epos in
				let actx = create_analyzer_context com {config with optimize = false} (field_identifier config c "__init__") e in
				let e = run_on_expr actx e in
				let e = match e.eexpr with
					| TFunction tf -> tf.tf_expr
					| _ -> die "" __LOC__
				in
				c.cl_init <- Some e
		end

	let run_on_type com config t =
		match t with
		| TClassDecl c when (is_ignored c.cl_meta) -> ()
		| TClassDecl c -> run_on_class com config c
		| TEnumDecl _ -> ()
		| TTypeDecl _ -> ()
		| TAbstractDecl _ -> ()

	let run_on_types com types =
		let config = get_base_config com in
		with_timer config.detail_times "" ["other"] (fun () ->
			if config.optimize && config.purity_inference then
				with_timer config.detail_times "" ["optimize";"purity-inference"] Purity.infer com;
			List.iter (run_on_type com config) types
		) ()
end
;;
Typecore.analyzer_run_on_expr_ref := (fun com identifier e ->
	let config = AnalyzerConfig.get_base_config com in
	(* We always want to optimize because const propagation might be required to obtain
	   a constant expression for inline field initializations (see issue #4977). *)
	let config = {config with AnalyzerConfig.optimize = true} in
	let actx = Run.create_analyzer_context com config identifier e in
	Run.run_on_expr actx e
)

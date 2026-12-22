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

open Globals
open Ast
open Type
open Common

(*
	A BasicBlock represents a node in the control flow. It has expression elements similar to TBlock in the AST,
	but also holds additional information related to control flow and variables.

	Basic blocks are created whenever it is relevant for control flow. They differ from TBlock in that only their
	final element can be a control flow expression (the terminator). As a consequence, a given TBlock is split up
	into several basic blocks when control flow expressions are encountered.
*)
module BasicBlock = struct
	type block_kind =
		| BKRoot                    (* The unique root block of the graph *)
		| BKNormal                  (* A normal block *)
		| BKFunctionBegin of tfunc  (* Entry block of a function *)
		| BKFunctionEnd             (* Exit block of a function *)
		| BKSub                     (* A sub block *)
		| BKConditional             (* A "then", "else" or "case" block *)
		| BKLoopHead                (* Header block of a loop *)
		| BKException               (* Relay block for exceptions *)
		| BKUnreachable             (* The unique unreachable block *)
		| BKCatch of tvar           (* A catch block *)

	(* Each pass marks both the edges it follows and the blocks it reaches. *)
	type flag =
		| FlagExecutable
		| FlagDce
		| FlagCopyPropagation

	type cfg_edge_kind =
		| CFGGoto                (* An unconditional branch *)
		| CFGFunction            (* Link to a function *)
		| CFGMaybeThrow          (* The block may or may not throw an exception *)
		| CFGCondBranch of texpr (* A conditional branch *)
		| CFGCondElse            (* A conditional alternative (else,default) *)

	and cfg_edge = {
		cfg_from : t;                           (* The source block *)
		cfg_to : t;                             (* The target block *)
		cfg_kind : cfg_edge_kind;               (* The edge kind *)
		mutable cfg_flags : int;                (* Edge flags *)
	}

	and syntax_edge =
		| SEIfThen of t * t * pos                                (* `if` with "then" and "next" *)
		| SEIfThenElse of t * t * t * Type.t * pos               (* `if` with "then", "else" and "next" *)
		| SESwitch of (texpr list * t) list * t option * t * pos (* `switch` with cases, "default" and "next" *)
		| SETry of t * t * (tvar * t) list * t *  pos            (* `try` with "exc", catches and "next" *)
		| SEWhile of t * t * pos                                 (* `while` with "body" and "next" *)
		| SESubBlock of t * t                                    (* "sub" with "next" *)
		| SEMerge of t                                           (* Merge to same block *)
		| SENone                                                 (* No syntax exit *)

	and suspend_call = {
		efun : texpr;      (* coroutine function expression *)
		args : texpr list; (* call arguments without the continuation *)
		pos : pos;         (* call position *)
	}

	and terminator_kind =
	| TermNone
	| TermCondBranch of texpr
	| TermReturn of pos
	| TermReturnValue of texpr * pos
	| TermBreak of pos
	| TermContinue of pos
	| TermThrow of texpr * pos

	and t = {
		bb_id : int;                          (* The unique ID of the block *)
		bb_type : Type.t;                     (* The block type *)
		bb_pos : pos;                         (* The block position *)
		bb_kind : block_kind;                 (* The block kind *)
		mutable bb_closed : bool;             (* Whether or not the block has been closed *)
		mutable bb_flags : int;
		(* elements *)
		mutable bb_el : texpr DynArray.t;     (* The block expressions *)
		mutable bb_phi : texpr DynArray.t;    (* SSA-phi expressions *)
		mutable bb_phi_visit : int;           (* Last variable index considered for phi insertion *)
		mutable bb_terminator : terminator_kind;
		(* relations *)
		mutable bb_outgoing : cfg_edge list;  (* Outgoing edges *)
		mutable bb_incoming : cfg_edge list;  (* Incoming edges *)
		mutable bb_dfs : int;                 (* DFS index during dominator inference, -1 if unvisited *)
		mutable bb_dominator : t;             (* The block's dominator *)
		mutable bb_dominated : t list;        (* The dominated blocks *)
		mutable bb_df : t list;               (* The dominance frontier *)
		mutable bb_syntax_edge : syntax_edge; (* The syntactic edge *)
		mutable bb_loop_groups : int list;    (* The loop groups this block belongs to *)
		mutable bb_scopes : int list;         (* The scopes this block belongs to *)
		(* variables *)
		mutable bb_var_writes : tvar list;    (* List of assigned variables *)
	}

	type texpr_lookup_target =
		| LUPhi of int
		| LUEl of int
		| LUTerm

	let int_of_flag (flag : flag) =
		Obj.magic flag

	let add_block_flag bb flag =
		bb.bb_flags <- set_flag bb.bb_flags (int_of_flag flag)

	let has_block_flag bb flag =
		has_flag bb.bb_flags (int_of_flag flag)

	let add_edge_flag edge flag =
		edge.cfg_flags <- set_flag edge.cfg_flags (int_of_flag flag)

	let has_edge_flag edge flag =
		has_flag edge.cfg_flags (int_of_flag flag)

	let s_block_kind = function
		| BKRoot -> "BKRoot"
		| BKNormal -> "BKNormal"
		| BKFunctionBegin _ -> "BKFunctionBegin"
		| BKFunctionEnd -> "BKFunctionEnd"
		| BKSub -> "BKSub"
		| BKConditional -> "BKConditional"
		| BKLoopHead -> "BKLoopHead"
		| BKException -> "BKException"
		| BKUnreachable -> "BKUnreachable"
		| BKCatch _ -> "BKCatch"

	let s_cfg_edge_kind = function
		| CFGGoto -> "CFGGoto"
		| CFGFunction -> "CFGFunction"
		| CFGMaybeThrow -> "CFGMaybeThrow"
		| CFGCondBranch e -> "CFGCondBranch " ^ (s_expr_pretty false "" false (s_type (print_context())) e)
		| CFGCondElse -> "CFGCondElse"

	(* expressions *)

	(* Most blocks have no phis and many consist only of a terminator.
	   Keep the empty array read-only; only these two functions append. *)
	let empty_exprs : texpr DynArray.t = DynArray.create()

	let add_texpr bb e =
		if bb.bb_el == empty_exprs then bb.bb_el <- DynArray.make 4;
		DynArray.add bb.bb_el e

	let add_phi_expr bb e =
		if bb.bb_phi == empty_exprs then bb.bb_phi <- DynArray.make 2;
		DynArray.add bb.bb_phi e

	let get_texpr bb luk = match luk with
		| LUPhi i ->
			DynArray.get bb.bb_phi i
		| LUEl i ->
			DynArray.get bb.bb_el i
		| LUTerm -> match bb.bb_terminator with
			| TermCondBranch e1
			| TermReturnValue(e1,_)
			| TermThrow(e1,_) ->
					e1
			| TermNone
			| TermReturn _
			| TermBreak _
			| TermContinue _ ->
				die "" __LOC__

	(* edges *)

	let set_syntax_edge bb se =
		bb.bb_syntax_edge <- se

	let add_cfg_edge bb_from bb_to kind =
		if bb_from.bb_kind <> BKUnreachable then begin
			let edge = { cfg_from = bb_from; cfg_to = bb_to; cfg_kind = kind; cfg_flags = 0 } in
			bb_from.bb_outgoing <- edge :: bb_from.bb_outgoing;
			bb_to.bb_incoming <- edge :: bb_to.bb_incoming;
		end

	let _create id kind t p =
		let rec bb = {
			bb_kind = kind;
			bb_id = id;
			bb_type = t;
			bb_pos = p;
			bb_closed = false;
			bb_flags = 0;
			bb_el = empty_exprs;
			bb_phi = empty_exprs;
			bb_phi_visit = -1;
			bb_terminator = TermNone;
			bb_outgoing = [];
			bb_incoming = [];
			bb_dfs = -1;
			bb_dominator = bb;
			bb_dominated = [];
			bb_df = [];
			bb_syntax_edge = SENone;
			bb_loop_groups = [];
			bb_var_writes = [];
			bb_scopes = [];
		} in
		bb

	let in_scope bb bb' = match bb'.bb_scopes with
		| [] -> abort (Printf.sprintf "Scope-less block (kind: %s)" (s_block_kind bb'.bb_kind)) bb'.bb_pos
		| scope :: _ -> List.mem scope bb.bb_scopes

	let terminator_map f term = match term with
		| TermCondBranch e1 ->
			TermCondBranch (f e1)
		| TermReturnValue(e1,p) ->
			TermReturnValue (f e1,p)
		| TermThrow(e1,p) ->
			TermThrow (f e1,p)
		| TermNone
		| TermReturn _
		| TermBreak _
		| TermContinue _ ->
			term

	let terminator_iter f term = match term with
			| TermCondBranch e1
			| TermReturnValue(e1,_)
			| TermThrow(e1,_) ->
				f e1
			| TermNone
			| TermReturn _
			| TermBreak _
			| TermContinue _ ->
				()
end

(*
	A Graph contains all relevant information for a given method. It is built from the field expression
	and then refined in subsequent modules such as Ssa.
*)
module Graph = struct
	open BasicBlock

	(* A single large array of variables or dominators can promote the
	   entire temporary graph. Grow these dense tables in small chunks. *)
	module Table = struct
		type 'a t = {
			mutable chunks : 'a array array;
			mutable length : int;
		}

		let shift = 5
		let chunk_size = 1 lsl shift
		let create () = {chunks = [||]; length = 0}
		let length t = t.length

		let add_chunk t index v =
			let chunk = Array.make chunk_size v in
			if index = Array.length t.chunks then begin
				let chunks = Array.make (max 1 (index * 2)) chunk in
				Array.blit t.chunks 0 chunks 0 index;
				t.chunks <- chunks
			end else
				t.chunks.(index) <- chunk

		let add t v =
			let i = t.length in
			let offset = i land (chunk_size - 1) in
			if offset = 0 then
				add_chunk t (i lsr shift) v
			else
				t.chunks.(i lsr shift).(offset) <- v;
			t.length <- i + 1

		let[@inline] get t i =
			if i < 0 || i >= t.length then raise (DynArray.Invalid_arg (i,"get","index"));
			t.chunks.(i lsr shift).(i land (chunk_size - 1))

		let iteri f t =
			for i = 0 to t.length - 1 do
				f i (get t i)
			done

		let iter f t = iteri (fun _ x -> f x) t
	end

	type tfunc_info = BasicBlock.t * Type.t * pos * tfunc
	type texpr_lookup = BasicBlock.t * texpr_lookup_target
	type var_write = BasicBlock.t list
	type 'a itbl = (int,'a) Hashtbl.t

	type var_info = {
		vi_var : tvar;                            (* The variable itself *)
		vi_extra : tvar_extra option;             (* The original v_extra *)
		vi_bb_declare : BasicBlock.t;             (* The block where this variable was declared *)
		mutable vi_origin : tvar;                 (* The origin variable of this variable *)
		mutable vi_writes : var_write;            (* A list of blocks that assign to this variable *)
		mutable vi_value : texpr_lookup option;   (* The value of this variable, if known *)
		mutable vi_ssa_edges : texpr_lookup list; (* The expressions this variable influences *)
		mutable vi_reaching_def : var_info option; (* The current reaching definition *)
	}

	type t = {
		mutable g_root : BasicBlock.t;             (* The unique root block *)
		mutable g_exit : BasicBlock.t;             (* The unique exit block *)
		mutable g_unreachable : BasicBlock.t;      (* The unique unreachable block *)
		mutable g_functions : tfunc_info itbl;     (* A map of functions, indexed by their block IDs *)
		mutable g_nodes : BasicBlock.t list;       (* A list of all blocks *)
		g_var_infos : var_info Table.t;            (* A map of variable information *)
		mutable g_loops : BasicBlock.t IntMap.t;   (* A map containing loop information *)
	}

	(* variables *)

	(* These temporary markers contain only the index, never graph or variable
	   data. Most methods fit in the same small range of indices. *)
	let index_marker i =
		Some (var_extra [] (Some (mk (TConst (TInt (Int32.of_int i))) t_dynamic null_pos)))

	let index_markers = Array.init 256 index_marker

	let create_var_info g bb v =
		let vi = {
			vi_var = v;
			vi_extra = v.v_extra;
			vi_bb_declare = bb;
			vi_origin = v;
			vi_writes = [];
			vi_value = None;
			vi_ssa_edges = [];
			vi_reaching_def = None;
		} in
		Table.add g.g_var_infos vi;
		let i = Table.length g.g_var_infos - 1 in
		v.v_extra <- if i < Array.length index_markers then index_markers.(i) else index_marker i;
		vi

	let var_index v = match v.v_extra with
		| Some {v_expr = Some {eexpr = TConst (TInt i32)}} -> Int32.to_int i32
		| _ -> raise Not_found

	let get_var_info g v = match var_index v with
		| i -> Table.get g.g_var_infos i
		| exception Not_found ->
			print_endline "Unbound variable, please report this";
			print_endline (Printer.s_tvar v);
			create_var_info g g.g_unreachable v

	let add_var_def bb vi =
		if bb.bb_id > 0 then begin
			bb.bb_var_writes <- vi.vi_var :: bb.bb_var_writes;
			vi.vi_writes <- bb :: vi.vi_writes;
		end

	let get_var_value (bb,luk) =
		match (get_texpr bb luk).eexpr with
		| TVar(_,Some e) | TBinop(OpAssign,_,e) -> e
		| _ -> die "" __LOC__

	let get_var_origin g v =
		(get_var_info g v).vi_origin

	(* nodes *)

	let add_function g tf t p bb =
		Hashtbl.add g.g_functions bb.bb_id (bb,t,p,tf)

	let alloc_id =
		let r = ref 1 in
		(fun () ->
			incr r;
			!r
		)

	let create_node g kind t p =
		let bb = BasicBlock._create (alloc_id()) kind t p in
		g.g_nodes <- bb :: g.g_nodes;
		bb

	let close_node bb =
		if bb.bb_id > 0 then begin
			assert(not bb.bb_closed);
			bb.bb_closed <- true
		end

	let iter_dom_tree_from g bb f =
		let rec loop bb =
			f bb;
			List.iter loop bb.bb_dominated
		in
		loop bb

	let iter_dom_tree g f =
		iter_dom_tree_from g g.g_root f

	let iter_edges_from g bb f =
		iter_dom_tree_from g bb (fun bb -> List.iter f bb.bb_outgoing)

	let iter_edges g f =
		iter_dom_tree g (fun bb -> List.iter f bb.bb_outgoing)

	(* graph *)

	let create t p =
		let bb_root = BasicBlock._create 1 BKRoot t p; in
		let bb_unreachable = BasicBlock._create 0 BKUnreachable t_dynamic null_pos in
		{
			g_root = bb_root;
			g_exit = bb_unreachable;
			g_unreachable = bb_unreachable;
			g_functions = Hashtbl.create 0;
			g_nodes = [bb_root];
			g_var_infos = Table.create ();
			g_loops = IntMap.empty;
		}

	let check_integrity g =
		List.iter (fun bb ->
			List.iter (fun edge ->
				if edge.cfg_to = g.g_unreachable then
					print_endline (Printf.sprintf "Outgoing edge from %i to the unreachable block" bb.bb_id)
				else if not (List.memq edge edge.cfg_to.bb_incoming) then
					print_endline (Printf.sprintf "Outgoing edge %i -> %i has no matching incoming edge" edge.cfg_from.bb_id edge.cfg_to.bb_id)
			) bb.bb_outgoing;
			List.iter (fun edge ->
				if edge.cfg_from == g.g_unreachable then
					print_endline (Printf.sprintf "Incoming edge to %i from the unreachable block" bb.bb_id)
				else if not (List.memq edge edge.cfg_from.bb_outgoing) then
					print_endline (Printf.sprintf "Incoming edge %i <- %i has no matching outgoing edge" edge.cfg_to.bb_id edge.cfg_from.bb_id)
			) bb.bb_incoming
		) g.g_nodes

	(* inference *)

	type dom_bb_info = {
		bb : BasicBlock.t;
		parent : dom_bb_info;
		mutable idom : dom_bb_info;
		mutable semi : int;
		mutable label : dom_bb_info;
		mutable ancestor : dom_bb_info;
		mutable bucket : dom_bb_info list;
	}

	(* Infers the immediate dominators for all reachable blocks. This function can be run multiple times
	   in case an update is necessary. *)
	let infer_immediate_dominators g =
		let nodes = Table.create () in
		let get_info bb = Table.get nodes bb.bb_dfs in
		let rec loop bb_parent bb =
			bb.bb_dominated <- [];
			bb.bb_dfs <- Table.length nodes;
			let rec bbi = {
				bb = bb;
				parent = bbi;
				idom = bbi;
				semi = bb.bb_dfs;
				label = bbi;
				ancestor = bbi;
				bucket = [];
			} in
			(* Keep the original label separate: it retains its DFS number even
			   when the working record's semi changes. *)
			let bbi = if bb == bb_parent then bbi else {bbi with parent = get_info bb_parent} in
			Table.add nodes bbi;
			List.iter (fun edge ->
				let bb_to = edge.cfg_to in
				if bb_to.bb_dfs = -1 then
					loop bb bb_to
			) bb.bb_outgoing
		in
		loop g.g_root g.g_root;
		(* Visit ancestors first, excluding the root. *)
		let rec path acc v =
			let a = v.ancestor in
			if a == a.ancestor then acc else path (v :: acc) a
		in
		let eval v =
			List.iter (fun v ->
				let a = v.ancestor in
				if a.label.semi < v.label.semi then v.label <- a.label
			) (path [] v);
			v.label
		in
		for i = Table.length nodes - 1 downto 1 do
			let w = Table.get nodes i in
			let semi = List.fold_left (fun acc edge ->
				min acc (eval (get_info edge.cfg_from)).semi) w.semi w.bb.bb_incoming
			in
			w.semi <- semi;
			let bbi = Table.get nodes semi in
			bbi.bucket <- w :: bbi.bucket;
			let parent = w.parent in
			w.ancestor <- parent;
			List.iter (fun v ->
				let u = eval v in
				v.idom <- if u.semi < v.semi then u else parent
			) parent.bucket;
			parent.bucket <- []
		done;
		for i = 1 to Table.length nodes - 1 do
			let w = Table.get nodes i in
			if w.idom != (Table.get nodes w.semi) then w.idom <- w.idom.idom
		done;
		Table.iter (fun bbi ->
			bbi.bb.bb_dfs <- -1;
			if bbi.idom != bbi then begin
				let bb = bbi.bb in
				let bb' = bbi.idom.bb in
				if bb != bb' then begin
					bb.bb_dominator <- bb';
					bb'.bb_dominated <- bb :: bb'.bb_dominated
				end
			end
		) nodes

	(* Infers the dominance frontier for all reachable blocks. This function should only be run once. *)
	let infer_dominance_frontier g =
		let rec loop target bb =
			if bb != g.g_unreachable && bb != target && bb != target.bb_dominator then begin
				bb.bb_df <- target :: bb.bb_df;
				if bb.bb_dominator != bb then loop target bb.bb_dominator
			end
		in
		iter_edges g (fun edge ->
			if edge.cfg_to != g.g_exit then loop edge.cfg_to edge.cfg_from
		)

	(* Infers variable declarations and definitions. This function should only be run once. *)
	let infer_var_writes g =
		iter_dom_tree g (fun bb ->
			begin match bb.bb_kind with
				| BKCatch v ->
					add_var_def bb (create_var_info g bb v)
				| BKFunctionBegin tf ->
					List.iter (fun (v,_) ->
						add_var_def bb (create_var_info g bb v)
					) tf.tf_args;
				| _ ->
					()
			end;
			let infer e = match e.eexpr with
			| TVar(v,eo) ->
				let vi = create_var_info g bb v in
				if eo <> None then add_var_def bb vi
			| TBinop(OpAssign,{eexpr = TLocal v},_) ->
				add_var_def bb (get_var_info g v)
			| _ ->
				()
			in
			DynArray.iter infer bb.bb_el;
			terminator_iter infer bb.bb_terminator;
		)

	(* Infers the scopes of all reachable blocks. This function can be run multiple times
	   in case an update is necessary *)
	let infer_scopes g =
		let next_scope_id = ref 0 in
		let next_scope scopes =
			incr next_scope_id;
			!next_scope_id :: scopes
		in
		let rec loop scopes bb =
			bb.bb_scopes <- scopes;
			begin match bb.bb_syntax_edge with
				| SEIfThen(bb_then,bb_next,_) ->
					loop (next_scope scopes) bb_then;
					loop scopes bb_next
				| SEIfThenElse(bb_then,bb_else,bb_next,_,_) ->
					loop (next_scope scopes) bb_then;
					loop (next_scope scopes) bb_else;
					loop scopes bb_next
				| SESwitch(cases,bbo,bb_next,_) ->
					List.iter (fun (_,bb_case) -> loop (next_scope scopes) bb_case) cases;
					(match bbo with None -> () | Some bb -> loop (next_scope scopes) bb);
					loop scopes bb_next;
				| SETry(bb_try,bb_exc,catches,bb_next,_) ->
					let scopes' = next_scope scopes in
					loop scopes' bb_try;
					loop scopes' bb_exc;
					List.iter (fun (_,bb_catch) -> loop (next_scope scopes) bb_catch) catches;
					loop scopes bb_next
				| SEWhile(bb_body,bb_next,_) ->
					let scopes' = next_scope scopes in
					loop scopes' bb_body;
					loop scopes bb_next;
				| SESubBlock(bb_sub,bb_next) ->
					loop (next_scope scopes) bb_sub;
					loop scopes bb_next
				| SEMerge bb ->
					loop scopes bb
				| SENone ->
					()
			end
		in
		Hashtbl.iter (fun _ (bb,_,_,_) -> loop [0] bb) g.g_functions
end

type analyzer_context = {
	com : Common.context;
	config : AnalyzerConfig.t;
	graph : Graph.t;
	temp_var_name : string;
	identifier : string;
	mutable entry : BasicBlock.t;
	mutable has_unbound : bool;
	mutable loop_counter : int;
	mutable loop_stack : int list;
	mutable debug_exprs : (string * texpr) list;
	mutable name_stack : string list;
	mutable did_optimize : bool;
}

let with_timer level identifier s f arg =
	let name = match level with
		| 1 -> "analyzer" :: s
		| 2 when identifier = "" -> "analyzer" :: s
		| 2 -> "analyzer" :: s @ [identifier]
		| _ -> ["analyzer"]
	in
	let timer = Timer.timer name in
	let r = f arg in
	timer();
	r

(* When timing is disabled return the pass itself, without a wrapper per call. *)
let time_pass ctx s f =
	if !Timer.measure_times then with_timer ctx.config.detail_times ctx.identifier s f else f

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
	(* Expressions are appended during lowering, then
	   revisited and rewritten in place by each graph pass. *)
	module ExprArray = struct
		type t = {
			mutable data : texpr array;
			mutable length : int;
		}

		let empty = {data = [||]; length = 0}

		(* A young initializer forces a minor collection when growing a large
		   array. Don't retain a replaced expression in the spare slots either. *)
		let unused = {eexpr = TConst TNull; etype = t_dynamic; epos = null_pos}

		let grow a i =
			assert (a != empty);
			if i = Sys.max_array_length then raise (DynArray.Invalid_arg (i + 1,"changelen","newlen"));
			let data = Array.make (min (2 * i) Sys.max_array_length) unused in
			Array.blit a.data 0 data 0 i;
			a.data <- data

		let add a e =
			let i = a.length in
			if i = Array.length a.data then grow a i;
			a.data.(i) <- e;
			a.length <- i + 1

		let get a i =
			if i < 0 || i >= a.length then raise (DynArray.Invalid_arg (i,"get","index"));
			a.data.(i)

		let iter f a =
			for i = 0 to a.length - 1 do f a.data.(i) done

		let map_in_place f a =
			for i = 0 to a.length - 1 do a.data.(i) <- f a.data.(i) done

		let mapi_in_place f a =
			for i = 0 to a.length - 1 do a.data.(i) <- f i a.data.(i) done

		let to_list a =
			let l = ref [] in
			for i = a.length - 1 downto 0 do l := a.data.(i) :: !l done;
			!l
	end

	(* Phis only exist in the graph. Keep the result and inputs directly;
	   the assignment and call wrappers are needed only for diagnostics. *)
	type phi = {
		mutable phi_var : tvar;
		phi_type : Type.t; (* The original local type, before renaming *)
		mutable phi_args : tvar list;
	}

	type phis = {
		mutable rows : phi array;
		mutable count : int;
	}

	let no_phis = {rows = [||]; count = 0}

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

	(* The first three passes mark both edges and blocks. *)
	type flag =
		| FlagExecutable
		| FlagDce
		| FlagCopyPropagation
		| FlagRenamed
		| FlagClosed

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
		mutable bb_flags : int;
		(* elements *)
		mutable bb_el : ExprArray.t;          (* The block expressions *)
		mutable bb_phi : phis;                (* SSA-phi definitions *)
		mutable bb_phi_visit : int;           (* Last variable index considered for phi insertion *)
		mutable bb_terminator : terminator_kind;
		(* relations *)
		mutable bb_outgoing : cfg_edge list;  (* Outgoing edges *)
		mutable bb_incoming : cfg_edge list;  (* Incoming edges *)
		mutable bb_dfs : int;                 (* DFS index during dominator inference, -1 if unvisited *)
		mutable bb_dominator : t;             (* The block's dominator *)
		mutable bb_dom_next : t;              (* Next block in dominator tree preorder *)
		mutable bb_dom_end : t;               (* First block after this subtree *)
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
	   Both empty arrays are shared and read-only. *)
	let add_texpr bb e =
		let open ExprArray in
		if bb.bb_el == empty then bb.bb_el <- {data = [|e;unused;unused;unused|]; length = 1}
		else add bb.bb_el e

	let add_phi bb phi =
		let a = bb.bb_phi in
		let i = a.count in
		if i = 0 then
			bb.bb_phi <- {rows = [|phi;phi|]; count = 1}
		else begin
			(* Rows stay in the array for the entire graph lifetime. Doubling
			   with append avoids a young initializer for large arrays. *)
			if i = Array.length a.rows then begin
				if i = Sys.max_array_length then raise (DynArray.Invalid_arg (i + 1,"changelen","newlen"));
				let extra = Sys.max_array_length - i in
				a.rows <- Array.append a.rows (if i <= extra then a.rows else Array.sub a.rows 0 extra)
			end;
			a.rows.(i) <- phi;
			a.count <- i + 1
		end

	let get_phi bb i =
		let a = bb.bb_phi in
		if i < 0 || i >= a.count then raise (DynArray.Invalid_arg (i,"get","index"));
		a.rows.(i)

	let phi_expr bb phi =
		let p = bb.bb_pos in
		let local v = mk (TLocal v) phi.phi_type p in
		let tag = mk (TConst (TString "phi")) t_dynamic p in
		let call = mk (TCall(tag,List.map local phi.phi_args)) t_dynamic p in
		mk (TBinop(OpAssign,local phi.phi_var,call)) t_dynamic p

	let get_texpr bb luk = match luk with
		| LUPhi i ->
			phi_expr bb (get_phi bb i)
		| LUEl i ->
			ExprArray.get bb.bb_el i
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

	let _create =
		(* Only the template needs recursive initialization. Allocate each
		   block once and set its self-link before exposing it. *)
		let rec empty = {
			bb_kind = BKUnreachable;
			bb_id = 0;
			bb_type = t_dynamic;
			bb_pos = null_pos;
			bb_flags = 0;
			bb_el = ExprArray.empty;
			bb_phi = no_phis;
			bb_phi_visit = -1;
			bb_terminator = TermNone;
			bb_outgoing = [];
			bb_incoming = [];
			bb_dfs = -1;
			bb_dominator = empty;
			bb_dom_next = empty;
			bb_dom_end = empty;
			bb_df = [];
			bb_syntax_edge = SENone;
			bb_loop_groups = [];
			bb_var_writes = [];
			bb_scopes = [];
		} in
		fun id kind t p ->
			let bb = {empty with bb_id = id; bb_kind = kind; bb_type = t; bb_pos = p} in
			bb.bb_dominator <- bb;
			bb

	let in_scope bb bb' = match bb'.bb_scopes with
		| [] -> abort (Printf.sprintf "Scope-less block (kind: %s)" (s_block_kind bb'.bb_kind)) bb'.bb_pos
		| scope :: _ -> List.memq scope bb.bb_scopes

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
		vi_old_index : int;                       (* The previous analyzer index *)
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

	let create_var_info g bb v =
		let vi = {
			vi_var = v;
			vi_old_index = v.v_analyzer_index;
			vi_bb_declare = bb;
			vi_origin = v;
			vi_writes = [];
			vi_value = None;
			vi_ssa_edges = [];
			vi_reaching_def = None;
		} in
		Table.add g.g_var_infos vi;
		v.v_analyzer_index <- Table.length g.g_var_infos - 1;
		vi

	let var_index v =
		let i = v.v_analyzer_index in
		if i < 0 then raise Not_found;
		i

	let get_var_info g v =
		let i = v.v_analyzer_index in
		if i >= 0 then
			Table.get g.g_var_infos i
		else begin
			print_endline "Unbound variable, please report this";
			print_endline (Printer.s_tvar v);
			create_var_info g g.g_unreachable v
		end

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
			assert(not (has_block_flag bb FlagClosed));
			add_block_flag bb FlagClosed
		end

	let iter_dom_tree_from g bb f =
		let rec loop f stop bb =
			f bb;
			if bb.bb_dom_next != stop then loop f stop bb.bb_dom_next
		in
		loop f bb.bb_dom_end bb

	let iter_dom_children bb f =
		let rec loop child =
			if child != bb.bb_dom_end then begin
				f child;
				loop child.bb_dom_end
			end
		in
		loop bb.bb_dom_next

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
		let rec outgoing bb = function
			| [] -> ()
			| edge :: rest ->
				if edge.cfg_to.bb_id = g.g_unreachable.bb_id && edge.cfg_to = g.g_unreachable then
					print_endline (Printf.sprintf "Outgoing edge from %i to the unreachable block" bb.bb_id)
				else if not (List.memq edge edge.cfg_to.bb_incoming) then
					print_endline (Printf.sprintf "Outgoing edge %i -> %i has no matching incoming edge" edge.cfg_from.bb_id edge.cfg_to.bb_id);
				outgoing bb rest
		in
		let rec incoming bb = function
			| [] -> ()
			| edge :: rest ->
				if edge.cfg_from == g.g_unreachable then
					print_endline (Printf.sprintf "Incoming edge to %i from the unreachable block" bb.bb_id)
				else if not (List.memq edge edge.cfg_from.bb_outgoing) then
					print_endline (Printf.sprintf "Incoming edge %i <- %i has no matching outgoing edge" edge.cfg_to.bb_id edge.cfg_from.bb_id);
				incoming bb rest
		in
		List.iter (fun bb ->
			outgoing bb bb.bb_outgoing;
			incoming bb bb.bb_incoming
		) g.g_nodes

	(* inference *)

	type dom_bb_info = {
		bb : BasicBlock.t;
		mutable idom : BasicBlock.t;
		mutable label : BasicBlock.t;
	}

	(* Infers the immediate dominators for all reachable blocks. This function can be run multiple times
	   in case an update is necessary. *)
	let infer_immediate_dominators g =
		let nodes = Table.create () in
		let get_info bb = Table.get nodes bb.bb_dfs in
		let rec loop parent bb =
			if bb.bb_dom_next != bb.bb_dom_end then
				bb.bb_dom_next <- bb.bb_dom_end;
			bb.bb_dfs <- Table.length nodes;
			let label = if parent == g.g_root then bb else parent in
			Table.add nodes {bb; idom = bb; label};
			edges bb bb.bb_outgoing
		and edges bb = function
			| [] -> ()
			| [edge] -> if edge.cfg_to.bb_dfs = -1 then loop bb edge.cfg_to
			| edge :: rest ->
				if edge.cfg_to.bb_dfs = -1 then loop bb edge.cfg_to;
				edges bb rest
		in
		loop g.g_root g.g_root;
		(* In the reverse sweep, only nodes numbered above i are linked to
		   their DFS parents. Stop at the first unlinked node or child of
		   the root, halving the linked path as we go. *)
		let rec eval i bb =
			if bb.bb_dfs >= 0 && bb.bb_dfs <= i then bb else
			let v = get_info bb in
			let p = v.label in
			if p == bb || p.bb_dfs <= i then p else begin
				v.label <- (get_info p).label;
				eval i v.label
			end
		in
		let rec earliest i best = function
			| [] -> best
			| edge :: rest ->
				let pred = eval i edge.cfg_from in
				earliest i (if pred.bb_dfs < best.bb_dfs then pred else best) rest
		in
		for i = Table.length nodes - 1 downto 1 do
			let w = Table.get nodes i in
			(* Earlier predecessors are DFS ancestors; later ones have been
			   linked up to the open DFS path. The earliest label (at least
			   the tree parent is a predecessor) is thus an ancestor of w.
			   Until that ancestor is linked, re-evaluating w cannot give a
			   smaller label, so no pending bucket or correction is needed. *)
			w.idom <- earliest i w.bb w.bb.bb_incoming
		done;
		Table.iter (fun bbi ->
			bbi.bb.bb_dfs <- -1;
			let bb = bbi.bb in
			let bb' = bbi.idom in
			if bb != bb' then begin
				bb.bb_dominator <- bb';
				(* Dominators come first in DFS order. Insert each block as
				   the first child, so its subtree ends at the old successor
				   and later passes can walk preorder in constant stack space. *)
				bb.bb_dom_end <- bb'.bb_dom_next;
				bb.bb_dom_next <- bb'.bb_dom_next;
				bb'.bb_dom_next <- bb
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
			ExprArray.iter infer bb.bb_el;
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
	mutable deep_sweep : bool;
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

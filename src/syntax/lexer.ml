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
open Globals

type error_msg =
	| Invalid_character of int
	| Unterminated_string
	| Unterminated_regexp
	| Unclosed_comment
	| Unclosed_code
	| Invalid_escape of char * (string option)
	| Invalid_option
	| Unterminated_markup

exception Error of error_msg * pos

(* Let sedlex's generated automata read the source string directly. Keep byte
   offsets for slicing and code point positions for Haxe. For malformed input,
   keep sedlex's lazy decoding so errors occur at exactly the same point. *)
module Sedlexing = struct
	open Extlib_leftovers

	type lexbuf =
		| Source of {
			text : string;
			length : int;
			mutable byte : int;
			mutable offset : int;
			mutable start_byte : int;
			mutable start : int;
			mutable marked_byte : int;
			mutable marked_offset : int;
			mutable action : int;
		}
		| Fallback of Sedlexing.lexbuf

	let from_string ?(offset=0) s =
		if UTF8.is_valid_unicode s then
			Source {text = s; length = String.length s; byte = 0; offset = max 0 offset;
				start_byte = 0; start = 0; marked_byte = 0; marked_offset = 0; action = -1}
		else begin
			let buf = Sedlexing.Utf8.from_string s in
			if offset > 0 then Sedlexing.set_position buf {Lexing.pos_fname = ""; pos_lnum = 1; pos_bol = 0; pos_cnum = offset};
			Fallback buf
		end

	let mark buf action = match buf with
		| Source b -> b.marked_byte <- b.byte; b.marked_offset <- b.offset; b.action <- action
		| Fallback b -> Sedlexing.mark b action

	let start buf = match buf with
		| Source b -> b.start_byte <- b.byte; b.start <- b.byte + b.offset; mark buf (-1)
		| Fallback b -> Sedlexing.start b

	let backtrack = function
		| Source b -> b.byte <- b.marked_byte; b.offset <- b.marked_offset; b.action
		| Fallback b -> Sedlexing.backtrack b

	(* The difference between character and byte positions only changes
	   for multibyte characters. Keep decoding out of the generated states. *)
	let[@inline never] next_slow = function
		| Source b ->
			let i = b.byte in
			let next = UTF8.next b.text i in
			b.offset <- b.offset + i + 1 - next;
			b.byte <- next;
			UCharExt.int_of_uchar (UTF8.look b.text i)
		| Fallback b -> match Sedlexing.next b with None -> -1 | Some c -> Uchar.to_int c

	let[@inline] __private__next_int buf = match buf with
		| Source b ->
			let i = b.byte in
			if i = b.length then -1 else begin
				let c = String.unsafe_get b.text i in
				if c < '\128' then begin
					b.byte <- i + 1;
					Char.code c
				end else next_slow buf
			end
		| Fallback _ -> next_slow buf

	(* Older sedlex versions generate calls to next instead. *)
	let next buf =
		let c = __private__next_int buf in
		if c < 0 then None else Some (Uchar.of_int c)

	let lexeme_start = function Source b -> b.start | Fallback b -> Sedlexing.lexeme_start b
	let lexeme_end = function Source b -> b.byte + b.offset | Fallback b -> Sedlexing.lexeme_end b

	let first_char = function
		| Source b -> UCharExt.int_of_uchar (UTF8.look b.text b.start_byte)
		| Fallback b -> Uchar.to_int (Sedlexing.lexeme_char b 0)

	let lexeme = function
		| Source b -> String.sub b.text b.start_byte (b.byte - b.start_byte)
		| Fallback b -> Sedlexing.Utf8.lexeme b
end

open Sedlexing

let lexbuf_from_string = Sedlexing.from_string

type xml_lexing_context = {
	open_tag : string;
	close_tag : string;
	lexbuf : Sedlexing.lexbuf;
}

let error_msg = function
	| Invalid_character c when c > 32 && c < 128 -> Printf.sprintf "Invalid character '%c'" (char_of_int c)
	| Invalid_character c -> Printf.sprintf "Invalid character 0x%.2X" c
	| Unterminated_string -> "Unterminated string"
	| Unterminated_regexp -> "Unterminated regular expression"
	| Unclosed_comment -> "Unclosed comment"
	| Unclosed_code -> "Unclosed code string"
	| Invalid_escape (c,None) -> Printf.sprintf "Invalid escape sequence \\%s" (Char.escaped c)
	| Invalid_escape (c,Some msg) -> Printf.sprintf "Invalid escape sequence \\%s. %s" (Char.escaped c) msg
	| Invalid_option -> "Invalid regular expression option"
	| Unterminated_markup -> "Unterminated markup literal"

type lexer_file = {
	lfile : string;
	mutable lline : int;
	mutable lmaxline : int;
	mutable llines : int array; (* Interleaved character offsets and logical line numbers *)
	mutable lcount : int;
	mutable lcached : int;
	mutable lsorted : bool;
	mutable llast : int;
	mutable llastindex : int;
	mutable lwatch : line_watch option;
}

and line_watch = {
	mutable token : unit ref option;
}

let make_file file =
	{
		lfile = file;
		lline = 1;
		lmaxline = 1;
		llines = [|0;1|];
		lcount = 1;
		lcached = 1;
		lsorted = true;
		llast = max_int;
		llastindex = 0;
		lwatch = None;
	}

(* All aliases of a line array share its invalidation cell. An append
   through a shorter snapshot can overwrite the prefix of a longer one,
   even when the latter's length and array identity are unchanged. *)
let share_lines f =
	match f.lwatch with
	| Some watch -> watch
	| None ->
		let watch = {token = None} in
		f.lwatch <- Some watch;
		watch

let watch_lines f =
	let watch = share_lines f in
	match watch.token with
	| Some token -> token
	| None ->
		let token = ref () in
		watch.token <- Some token;
		token

let same_lines f token = match f.lwatch with
	| Some {token = Some current} -> current == token
	| _ -> false

let copy_file source dest =
	ignore (share_lines source);
	dest.lwatch <- source.lwatch;
	dest.lline <- source.lline;
	dest.lmaxline <- source.lmaxline;
	(* Parsing a string can append lines. A snapshot only needs the length
	   of the existing prefix, which the nested parser never overwrites. *)
	dest.llines <- source.llines;
	dest.lcount <- source.lcount;
	dest.lcached <- source.lcached;
	dest.lsorted <- source.lsorted;
	dest.llast <- source.llast;
	dest.llastindex <- source.llastindex

let print_file file =
	let lines n reverse =
		String.concat ";" (List.init n (fun i ->
			let j = 2 * (if reverse then n - i - 1 else i) in
			Printf.sprintf "(%i,%i)" file.llines.(j) file.llines.(j+1)
		))
	in
	let sllines = lines file.lcount true in
	let slalines = lines file.lcached false in
	Printf.sprintf "lfile: %s\nlline: %i\nlmaxline: %i\nllines: [%s]\nlalines: [%s]\nllast: %i\nllastindex: %i" file.lfile file.lline file.lmaxline sllines slalines file.llast file.llastindex

let cur = ref (make_file "")

let all_files = Hashtbl.create 0

let buf = Buffer.create 100

let error e pos =
	raise (Error (e,{ pmin = pos; pmax = pos; pfile = !cur.lfile }))

let keywords =
	let h = Hashtbl.create 3 in
	List.iter (fun k -> Hashtbl.add h (s_keyword k) k)
		[Function;Class;Static;Var;If;Else;While;Do;For;
		Break;Return;Continue;Extends;Implements;Import;
		Switch;Case;Default;Public;Private;Try;Untyped;
		Catch;New;This;Throw;Extern;Enum;In;Interface;
		Cast;Override;Dynamic;Typedef;Package;
		Inline;Using;Null;True;False;Abstract;Macro;Final;
		Operator;Overload];
	h

let is_valid_identifier s =
	if String.length s = 0 then
		false
	else
		try
			for i = 0 to String.length s - 1 do
				match String.unsafe_get s i with
				| 'a'..'z' | 'A'..'Z' | '_' -> ()
				| '0'..'9' when i > 0 -> ()
				| _ -> raise Exit
			done;
			if Hashtbl.mem keywords s then raise Exit;
			true
		with Exit ->
			false

let split_suffix s is_int =
	let len = String.length s in
	let rec loop i pivot =
		if i = len then begin
			match pivot with
			| None ->
				(s,None)
			| Some pivot ->
				(* There might be a _ at the end of the literal because we allow _f64 and such *)
				let literal_length = if String.unsafe_get s (pivot - 1) = '_' then pivot - 1 else pivot in
				let literal = String.sub s 0 literal_length in
				let suffix  = String.sub s pivot (len - pivot) in
				(literal, Some suffix)
		end else begin
			let c = String.unsafe_get s i in
			match c with
			| 'i' | 'u' ->
				loop (i + 1) (Some i)
			| 'f' when not is_int ->
				loop (i + 1) (Some i)
			| _ ->
				loop (i + 1) pivot
		end
	in
	loop 0 None

let split_int_suffix s =
	let (literal,suffix) = split_suffix s true in
	Const (Int (literal,suffix))

let split_float_suffix s =
	let (literal,suffix) = split_suffix s false in
	Const (Float (literal,suffix))

let init file =
	let f = make_file file in
	cur := f;
	Hashtbl.replace all_files file f

let save() =
	!cur

let reinit file =
	let old_file = try Some (Hashtbl.find all_files file) with Not_found -> None in
	let old_cur = !cur in
	init file;
	(fun () ->
		cur := old_cur;
		Option.may (Hashtbl.replace all_files file) old_file;
	)

let restore c =
	cur := c

let add_line f offset =
	let i = 2 * f.lcount in
	if i = Array.length f.llines then begin
		let lines = Array.make (max 16 (i * 2)) 0 in
		Array.blit f.llines 0 lines 0 i;
		(* Only the writer moves to the new array. Existing snapshots
		   still refer to the unmodified old array. *)
		f.lwatch <- None;
		f.llines <- lines
	end else (match f.lwatch with
		| Some ({token = Some _} as watch) -> watch.token <- None
		| _ -> ());
	if offset < f.llines.(i - 2) then f.lsorted <- false;
	f.lline <- f.lline + 1;
	f.llines.(i) <- offset;
	f.llines.(i+1) <- f.lline;
	f.lcount <- f.lcount + 1

let newline lexbuf =
	add_line !cur (lexeme_end lexbuf)

let rec search_line (lines : int array) p lo hi =
	let mid = (lo + hi) lsr 1 in
	if mid = lo then lo
	else if Array.unsafe_get lines (2 * mid) > p then search_line lines p lo mid
	else search_line lines p mid hi

(* Source maps usually move forward a few lines at a time. Bound the
   sequential search so large jumps still take logarithmic time. *)
let rec advance_line lines p i count limit =
	if i + 1 = count || Array.unsafe_get lines (2 * i + 2) > p then i
	else if i = limit then search_line lines p (i + 1) count
	else advance_line lines p (i + 1) count limit

let find_line p f =
	(* A #line directive can change the logical line independently of the
	   number of entries. Keep the same cache invalidation rule. *)
	if f.lmaxline <> f.lline then begin
		f.lmaxline <- f.lline;
		f.lcached <- f.lcount;
		f.llast <- max_int;
		f.llastindex <- 0;
	end;
	let lines = f.llines and i = f.llastindex and count = f.lcached in
	let offset = Array.unsafe_get lines (2 * i) in
	let next = if i + 1 = count then max_int else Array.unsafe_get lines (2 * i + 2) in
	let index =
		if p >= f.llast && p >= offset && p < next then
			i
		else begin
			(* A nested parse may append offsets before the previous line. *)
			let index = if f.lsorted && p >= offset then
				advance_line lines p i count (i + 8)
			else
				search_line lines p 0 count
			in
			f.llast <- p;
			f.llastindex <- index;
			index
		end
	in
	Array.unsafe_get lines (2 * index + 1), p - Array.unsafe_get lines (2 * index)

(* resolve a position within a non-haxe file by counting newlines *)
let resolve_pos file =
	let ch = open_in_bin file in
	let f = make_file file in
	let rec loop p =
		let inc i () =
			add_line f (p + i);
			i
		in
		let i = match input_char ch with
			| '\n' -> inc 1
			| '\r' ->
				ignore(input_char ch);
				inc 2
			| c -> (fun () ->
				let rec skip n =
					if n > 0 then begin
						ignore(input_char ch);
						skip (n - 1)
					end
				in
				let code = int_of_char c in
				if code < 0xC0 then ()
				else if code < 0xE0 then skip 1
				else if code < 0xF0 then skip 2
				else skip 3;
				1
			)
		in
		loop (p + i())
	in
	try
		loop 0
	with End_of_file ->
		close_in ch;
		f

let find_file file =
	try
		Hashtbl.find all_files file
	with Not_found ->
		try
			let f = resolve_pos file in
			Hashtbl.add all_files file f;
			f
		with Sys_error _ ->
			make_file file

let find_pos p =
	find_line p.pmin (find_file p.pfile)

let get_error_line p =
	let l, _ = find_pos p in
	l

let old_format = ref false

let get_pos_coords p =
	let file = find_file p.pfile in
	let l1, p1 = find_line p.pmin file in
	let l2, p2 = find_line p.pmax file in
	if !old_format then
		l1, p1, l2, p2
	else
		l1, p1+1, l2, p2+1

let get_error_pos printer p =
	if p.pmin = -1 then
		"(unknown)"
	else
		let l1, p1, l2, p2 = get_pos_coords p in
		if l1 = l2 then begin
			let s = (if p1 = p2 then Printf.sprintf " %d" p1 else Printf.sprintf "s %d-%d" p1 p2) in
			Printf.sprintf "%s character%s" (printer p.pfile l1) s
		end else
			Printf.sprintf "%s lines %d-%d" (printer p.pfile l1) l1 l2
;;
Globals.get_error_pos_ref := get_error_pos

let reset() = Buffer.reset buf
let contents() = Buffer.contents buf
let store = function
	| Source b -> Buffer.add_substring buf b.text b.start_byte (b.byte - b.start_byte)
	| Fallback _ as lexbuf -> Buffer.add_string buf (lexeme lexbuf)
let add c = Buffer.add_string buf c

let mk_tok t pmin pmax =
	t , { pfile = !cur.lfile; pmin = pmin; pmax = pmax }

let mk lexbuf t =
	mk_tok t (lexeme_start lexbuf) (lexeme_end lexbuf)

let mk_ident lexbuf =
	let s = lexeme lexbuf in
	mk lexbuf (Const (Ident s))

let mk_keyword lexbuf kwd =
	mk lexbuf (Kwd kwd)

let invalid_char lexbuf =
	error (Invalid_character (first_char lexbuf)) (lexeme_start lexbuf)

let ident = [%sedlex.regexp?
	(
		Star '_',
		'a'..'z',
		Star ('_' | 'a'..'z' | 'A'..'Z' | '0'..'9')
	)
	|
	Plus '_'
	|
	(
		Plus '_',
		'0'..'9',
		Star ('_' | 'a'..'z' | 'A'..'Z' | '0'..'9')
	)
]

let sharp_ident = [%sedlex.regexp?
	(
		('a'..'z' | 'A'..'Z' | '_'),
		Star ('a'..'z' | 'A'..'Z' | '0'..'9' | '_'),
		Star (
			'.',
			('a'..'z' | 'A'..'Z' | '_'),
			Star ('a'..'z' | 'A'..'Z' | '0'..'9' | '_')
		)
	)
]

let is_whitespace = function
	| ' ' | '\n' | '\r' | '\t' -> true
	| _ -> false

let string_is_whitespace s =
	try
		for i = 0 to String.length s - 1 do
			if not (is_whitespace (String.unsafe_get s i)) then
				raise Exit
		done;
		true
	with Exit ->
		false

let idtype = [%sedlex.regexp? Star '_', 'A'..'Z', Star ('_' | 'a'..'z' | 'A'..'Z' | '0'..'9')]

let digit = [%sedlex.regexp? '0'..'9']
let sep_digit = [%sedlex.regexp? Opt '_', digit]
let integer_digits = [%sedlex.regexp? (digit, Star sep_digit)]
let hex_digit = [%sedlex.regexp? '0'..'9'|'a'..'f'|'A'..'F']
let sep_hex_digit = [%sedlex.regexp? Opt '_', hex_digit]
let hex_digits = [%sedlex.regexp? (hex_digit, Star sep_hex_digit)]
let integer = [%sedlex.regexp? ('1'..'9', Star sep_digit) | '0']

let integer_suffix = [%sedlex.regexp? Opt '_', ('i'|'u'), Plus integer]

let float_suffix = [%sedlex.regexp? Opt '_', 'f', Plus integer]

(* https://www.w3.org/TR/xml/#sec-common-syn plus '$' for JSX *)
let xml_name_start_char = [%sedlex.regexp? '$' | ':' | 'A'..'Z' | '_' | 'a'..'z' | 0xC0 .. 0xD6 | 0xD8 .. 0xF6 | 0xF8 .. 0x2FF | 0x370 .. 0x37D | 0x37F .. 0x1FFF | 0x200C .. 0x200D | 0x2070 .. 0x218F | 0x2C00 .. 0x2FEF | 0x3001 .. 0xD7FF | 0xF900 .. 0xFDCF | 0xFDF0 .. 0xFFFD | 0x10000 .. 0xEFFFF]
let xml_name_char = [%sedlex.regexp? xml_name_start_char | '-' | '.' | '0'..'9' | 0xB7 | 0x0300 .. 0x036F | 0x203F .. 0x2040]
let xml_name = [%sedlex.regexp? Opt(xml_name_start_char, Star xml_name_char)]

external comment_text : string -> int -> int -> int = "haxe_comment_text" [@@noalloc]

(* Keep the terminator and multibyte decoding in sedlex. *)
let rec comment_ascii s i len offset =
	let stop = comment_text s i len in
	if stop > i then Buffer.add_substring buf s i (stop - i);
	if stop = len then stop else
	match String.unsafe_get s stop with
	| ('\n' | '\r') as c ->
		let next = stop + 1 in
		let next = if c = '\r' && next < len && String.unsafe_get s next = '\n' then next + 1 else next in
		add_line !cur (next + offset);
		Buffer.add_substring buf s stop (next - stop);
		comment_ascii s next len offset
	| '*' when stop + 1 = len || String.unsafe_get s (stop + 1) <> '/' ->
		Buffer.add_substring buf s stop 1;
		comment_ascii s (stop + 1) len offset
	| _ -> stop

let rec skip_header lexbuf =
	match%sedlex lexbuf with
	| 0xfeff -> skip_header lexbuf
	| "#!", Star (Compl ('\n' | '\r')) -> skip_header lexbuf
	| "" | eof -> ()
	| _ -> die "" __LOC__

let rec read_token lexbuf =
	match%sedlex lexbuf with
	| eof -> mk lexbuf Eof
	| Plus (Chars " \t") -> read_token lexbuf
	| "\r\n" -> newline lexbuf; read_token lexbuf
	| '\n' | '\r' -> newline lexbuf; read_token lexbuf
	| "0x", Plus hex_digits, Opt integer_suffix ->
		mk lexbuf (split_int_suffix (lexeme lexbuf))
	| integer, Opt integer_suffix ->
		mk lexbuf (split_int_suffix (lexeme lexbuf))
	| integer, float_suffix ->
		mk lexbuf (split_float_suffix (lexeme lexbuf))
	| integer, '.', Plus integer_digits, Opt float_suffix -> mk lexbuf (split_float_suffix (lexeme lexbuf))
	| '.', Plus integer_digits, Opt float_suffix -> mk lexbuf (split_float_suffix (lexeme lexbuf))
	| integer, ('e'|'E'), Opt ('+'|'-'), Plus integer_digits, Opt float_suffix -> mk lexbuf (split_float_suffix (lexeme lexbuf))
	| integer, '.', Star digit, ('e'|'E'), Opt ('+'|'-'), Plus integer_digits, Opt float_suffix -> mk lexbuf (split_float_suffix (lexeme lexbuf))
	| integer, "..." ->
		let s = lexeme lexbuf in
		mk lexbuf (IntInterval (String.sub s 0 (String.length s - 3)))
	| "//", Star (Compl ('\n' | '\r')) ->
		let s = lexeme lexbuf in
		mk lexbuf (CommentLine (String.sub s 2 ((String.length s)-2)))
	| "++" -> mk lexbuf (Unop Increment)
	| "--" -> mk lexbuf (Unop Decrement)
	| "~"  -> mk lexbuf (Unop NegBits)
	| "%=" -> mk lexbuf (Binop (OpAssignOp OpMod))
	| "&=" -> mk lexbuf (Binop (OpAssignOp OpAnd))
	| "|=" -> mk lexbuf (Binop (OpAssignOp OpOr))
	| "^=" -> mk lexbuf (Binop (OpAssignOp OpXor))
	| "+=" -> mk lexbuf (Binop (OpAssignOp OpAdd))
	| "-=" -> mk lexbuf (Binop (OpAssignOp OpSub))
	| "*=" -> mk lexbuf (Binop (OpAssignOp OpMult))
	| "/=" -> mk lexbuf (Binop (OpAssignOp OpDiv))
	| "<<=" -> mk lexbuf (Binop (OpAssignOp OpShl))
	| "||=" -> mk lexbuf (Binop (OpAssignOp OpBoolOr))
	| "&&=" -> mk lexbuf (Binop (OpAssignOp OpBoolAnd))
	| "??=" -> mk lexbuf (Binop (OpAssignOp OpNullCoal))
(*//| ">>=" -> mk lexbuf (Binop (OpAssignOp OpShr)) *)
(*//| ">>>=" -> mk lexbuf (Binop (OpAssignOp OpUShr)) *)
	| "==" -> mk lexbuf (Binop OpEq)
	| "!=" -> mk lexbuf (Binop OpNotEq)
	| "<=" -> mk lexbuf (Binop OpLte)
(*//| ">=" -> mk lexbuf (Binop OpGte) *)
	| "&&" -> mk lexbuf (Binop OpBoolAnd)
	| "||" -> mk lexbuf (Binop OpBoolOr)
	| "<<" -> mk lexbuf (Binop OpShl)
	| "->" -> mk lexbuf Arrow
	| "..." -> mk lexbuf Spread
	| "=>" -> mk lexbuf (Binop OpArrow)
	| "!" -> mk lexbuf (Unop Not)
	| "<" -> mk lexbuf (Binop OpLt)
	| ">" -> mk lexbuf (Binop OpGt)
	| ";" -> mk lexbuf Semicolon
	| ":" -> mk lexbuf DblDot
	| "," -> mk lexbuf Comma
	| "." -> mk lexbuf Dot
	| "?." -> mk lexbuf QuestionDot
	| "%" -> mk lexbuf (Binop OpMod)
	| "&" -> mk lexbuf (Binop OpAnd)
	| "|" -> mk lexbuf (Binop OpOr)
	| "^" -> mk lexbuf (Binop OpXor)
	| "+" -> mk lexbuf (Binop OpAdd)
	| "*" -> mk lexbuf (Binop OpMult)
	| "/" -> mk lexbuf (Binop OpDiv)
	| "-" -> mk lexbuf (Binop OpSub)
	| "=" -> mk lexbuf (Binop OpAssign)
	| "[" -> mk lexbuf BkOpen
	| "]" -> mk lexbuf BkClose
	| "{" -> mk lexbuf BrOpen
	| "}" -> mk lexbuf BrClose
	| "(" -> mk lexbuf POpen
	| ")" -> mk lexbuf PClose
	| "??" -> mk lexbuf (Binop OpNullCoal)
	| "?" -> mk lexbuf Question
	| "@" -> mk lexbuf At

	| "/*" ->
		reset();
		let pmin = lexeme_start lexbuf in
		let pmax = (try comment lexbuf with Exit -> error Unclosed_comment pmin) in
		mk_tok (Comment (contents())) pmin pmax;
	| '"' ->
		reset();
		let pmin = lexeme_start lexbuf in
		let pmax = (try string lexbuf with Exit -> error Unterminated_string pmin) in
		let str = (try unescape (contents()) with Invalid_escape_sequence(c,i,msg) -> error (Invalid_escape (c,msg)) (pmin + i)) in
		mk_tok (Const (String(str,SDoubleQuotes))) pmin pmax;
	| "'" ->
		reset();
		let pmin = lexeme_start lexbuf in
		let pmax = (try string2 lexbuf with Exit -> error Unterminated_string pmin) in
		let str = (try unescape (contents()) with Invalid_escape_sequence(c,i,msg) -> error (Invalid_escape (c,msg)) (pmin + i)) in
		mk_tok (Const (String(str,SSingleQuotes))) pmin pmax;
	| "~/" ->
		reset();
		let pmin = lexeme_start lexbuf in
		let options, pmax = (try regexp lexbuf with Exit -> error Unterminated_regexp pmin) in
		let str = contents() in
		mk_tok (Const (Regexp (str,options))) pmin pmax;
	| '#', ident ->
		let v = lexeme lexbuf in
		let v = String.sub v 1 (String.length v - 1) in
		mk lexbuf (Sharp v)
	| '$', Star ('_' | 'a'..'z' | 'A'..'Z' | '0'..'9') ->
		let v = lexeme lexbuf in
		let v = String.sub v 1 (String.length v - 1) in
		mk lexbuf (Dollar v)
	(* type decl *)
	| "package" -> mk_keyword lexbuf Package
	| "import" -> mk_keyword lexbuf Import
	| "using" -> mk_keyword lexbuf Using
	| "class" -> mk_keyword lexbuf Class
	| "interface" -> mk_keyword lexbuf Interface
	| "enum" -> mk_keyword lexbuf Enum
	| "abstract" -> mk_keyword lexbuf Abstract
	| "typedef" -> mk_keyword lexbuf Typedef
	(* relations *)
	| "extends" -> mk_keyword lexbuf Extends
	| "implements" -> mk_keyword lexbuf Implements
	(* modifier *)
	| "extern" -> mk_keyword lexbuf Extern
	| "static" -> mk_keyword lexbuf Static
	| "public" -> mk_keyword lexbuf Public
	| "private" -> mk_keyword lexbuf Private
	| "override" -> mk_keyword lexbuf Override
	| "dynamic" -> mk_keyword lexbuf Dynamic
	| "inline" -> mk_keyword lexbuf Inline
	| "macro" -> mk_keyword lexbuf Macro
	| "final" -> mk_keyword lexbuf Final
	| "operator" -> mk_keyword lexbuf Operator
	| "overload" -> mk_keyword lexbuf Overload
	(* fields *)
	| "function" -> mk_keyword lexbuf Function
	| "var" -> mk_keyword lexbuf Var
	(* values *)
	| "null" -> mk_keyword lexbuf Null
	| "true" -> mk_keyword lexbuf True
	| "false" -> mk_keyword lexbuf False
	| "this" -> mk_keyword lexbuf This
	(* expr *)
	| "if" -> mk_keyword lexbuf If
	| "else" -> mk_keyword lexbuf Else
	| "while" -> mk_keyword lexbuf While
	| "do" -> mk_keyword lexbuf Do
	| "for" -> mk_keyword lexbuf For
	| "break" -> mk_keyword lexbuf Break
	| "continue" -> mk_keyword lexbuf Continue
	| "return" -> mk_keyword lexbuf Return
	| "switch" -> mk_keyword lexbuf Switch
	| "case" -> mk_keyword lexbuf Case
	| "default" -> mk_keyword lexbuf Default
	| "throw" -> mk_keyword lexbuf Throw
	| "try" -> mk_keyword lexbuf Try
	| "catch" -> mk_keyword lexbuf Catch
	| "untyped" -> mk_keyword lexbuf Untyped
	| "new" -> mk_keyword lexbuf New
	| "in" -> mk_keyword lexbuf In
	| "cast" -> mk_keyword lexbuf Cast
	| ident -> mk_ident lexbuf
	| idtype -> mk lexbuf (Const (Ident (lexeme lexbuf)))
	| _ -> invalid_char lexbuf

and comment lexbuf =
	(* Copy ASCII runs and track newlines before restarting the automaton. *)
	(match lexbuf with
	| Source b ->
		b.byte <- comment_ascii b.text b.byte b.length b.offset
	| Fallback _ -> ());
	match%sedlex lexbuf with
	| eof -> raise Exit
	| '\n' | '\r' | "\r\n" -> newline lexbuf; store lexbuf; comment lexbuf
	| "*/" -> lexeme_end lexbuf
	| '*' -> store lexbuf; comment lexbuf
	| Plus (Compl ('*' | '\n' | '\r')) -> store lexbuf; comment lexbuf
	| _ -> die "" __LOC__

and string lexbuf =
	match%sedlex lexbuf with
	| eof -> raise Exit
	| '\n' | '\r' | "\r\n" -> newline lexbuf; store lexbuf; string lexbuf
	| "\\\"" -> store lexbuf; string lexbuf
	| "\\\\" -> store lexbuf; string lexbuf
	| '\\' -> store lexbuf; string lexbuf
	| '"' -> lexeme_end lexbuf
	| Plus (Compl ('"' | '\\' | '\r' | '\n')) -> store lexbuf; string lexbuf
	| _ -> die "" __LOC__

and string2 lexbuf =
	match%sedlex lexbuf with
	| eof -> raise Exit
	| '\n' | '\r' | "\r\n" -> newline lexbuf; store lexbuf; string2 lexbuf
	| '\\' -> store lexbuf; string2 lexbuf
	| "\\\\" -> store lexbuf; string2 lexbuf
	| "\\'" -> store lexbuf; string2 lexbuf
	| "'" -> lexeme_end lexbuf
	| "$$" | "\\$" | '$' -> store lexbuf; string2 lexbuf
	| "${" ->
		let pmin = lexeme_start lexbuf in
		store lexbuf;
		(try code_string lexbuf 0 with Exit -> error Unclosed_code pmin);
		string2 lexbuf;
	| Plus (Compl ('\'' | '\\' | '\r' | '\n' | '$')) -> store lexbuf; string2 lexbuf
	| _ -> die "" __LOC__

and code_string lexbuf open_braces =
	match%sedlex lexbuf with
	| eof -> raise Exit
	| '\n' | '\r' | "\r\n" -> newline lexbuf; store lexbuf; code_string lexbuf open_braces
	| '{' -> store lexbuf; code_string lexbuf (open_braces + 1)
	| '/' -> store lexbuf; code_string lexbuf open_braces
	| '}' ->
		store lexbuf;
		if open_braces > 0 then code_string lexbuf (open_braces - 1)
	| '"' ->
		add "\"";
		let pmin = lexeme_start lexbuf in
		(try ignore(string lexbuf) with Exit -> error Unterminated_string pmin);
		add "\"";
		code_string lexbuf open_braces
	| "'" ->
		add "'";
		let pmin = lexeme_start lexbuf in
		(try ignore(string2 lexbuf) with Exit -> error Unterminated_string pmin);
		add "'";
		code_string lexbuf open_braces
	| "/*" ->
		let pmin = lexeme_start lexbuf in
		let save = contents() in
		reset();
		(try ignore(comment lexbuf) with Exit -> error Unclosed_comment pmin);
		reset();
		Buffer.add_string buf save;
		code_string lexbuf open_braces
	| "//", Star (Compl ('\n' | '\r')) -> store lexbuf; code_string lexbuf open_braces
	| Plus (Compl ('/' | '"' | '\'' | '{' | '}' | '\n' | '\r')) -> store lexbuf; code_string lexbuf open_braces
	| _ -> die "" __LOC__

and regexp lexbuf =
	match%sedlex lexbuf with
	| eof | '\n' | '\r' -> raise Exit
	| '\\', '/' -> add "/"; regexp lexbuf
	| '\\', 'r' -> add "\r"; regexp lexbuf
	| '\\', 'n' -> add "\n"; regexp lexbuf
	| '\\', 't' -> add "\t"; regexp lexbuf
	| '\\', ('\\' | '$' | '.' | '*' | '+' | '^' | '|' | '{' | '}' | '[' | ']' | '(' | ')' | '?' | '-' | '0'..'9') -> add (lexeme lexbuf); regexp lexbuf
	| '\\', ('w' | 'W' | 'b' | 'B' | 's' | 'S' | 'd' | 'D' | 'x') -> add (lexeme lexbuf); regexp lexbuf
	| '\\', ('u' | 'U'), ('0'..'9' | 'a'..'f' | 'A'..'F'), ('0'..'9' | 'a'..'f' | 'A'..'F'), ('0'..'9' | 'a'..'f' | 'A'..'F'), ('0'..'9' | 'a'..'f' | 'A'..'F') -> add (lexeme lexbuf); regexp lexbuf
	| '\\', Compl '\\' -> error (Invalid_character (first_char lexbuf)) (lexeme_end lexbuf - 1)
	| '/' -> regexp_options lexbuf, lexeme_end lexbuf
	| Plus (Compl ('\\' | '/' | '\r' | '\n')) -> store lexbuf; regexp lexbuf
	| _ -> die "" __LOC__

and regexp_options lexbuf =
	match%sedlex lexbuf with
	| 'g' | 'i' | 'm' | 's' | 'u' ->
		let l = lexeme lexbuf in
		l ^ regexp_options lexbuf
	| 'a'..'z' -> error Invalid_option (lexeme_start lexbuf)
	| "" -> ""
	| _ -> die "" __LOC__

and not_xml ctx depth in_open =
	let lexbuf = ctx.lexbuf in
	match%sedlex lexbuf with
	| eof ->
		raise Exit
	| '\n' | '\r' | "\r\n" ->
		newline lexbuf;
		store lexbuf;
		not_xml ctx depth in_open
	(* closing tag *)
	| '<','/',xml_name,'>' ->
		let s = lexeme lexbuf in
		Buffer.add_string buf s;
		(* If it matches our document close tag, finish or decrease depth. *)
		if s = ctx.close_tag then begin
			if depth = 0 then lexeme_end lexbuf
			else not_xml ctx (depth - 1) false
		end else
			not_xml ctx depth false
	(* opening tag *)
	| '<',xml_name ->
		let s = lexeme lexbuf in
		Buffer.add_string buf s;
		(* If it matches our document open tag, increase depth and set in_open to true. *)
		let depth,in_open = if s = ctx.open_tag then depth + 1,true else depth,false in
		not_xml ctx depth in_open
	(* /> *)
	| '/','>' ->
		let s = lexeme lexbuf in
		Buffer.add_string buf s;
		(* We only care about this if we are still in the opening tag, i.e. if it wasn't closed yet.
		   In that case, decrease depth and finish if it's 0. *)
		let depth = if in_open then depth - 1 else depth in
		if depth < 0 then lexeme_end lexbuf
		else not_xml ctx depth false
	| '<' | '/' | '>' ->
		store lexbuf;
		not_xml ctx depth in_open
	| Plus (Compl ('<' | '/' | '>' | '\n' | '\r')) ->
		store lexbuf;
		not_xml ctx depth in_open
	| _ ->
		die "" __LOC__

type token_action =
	| Skip
	| Newline
	| Emit of token
	| Word of int * (string * token * int) list array
	| Read

let token_actions =
	(* Use sedlex's own accepting actions for backtracking. Leading underscores
	   can introduce either kind of identifier, so leave those to the automaton. *)
	let word_action name =
		let lexbuf = lexbuf_from_string name in
		let t,_ = read_token lexbuf in
		t,backtrack lexbuf
	in
	let lower = snd (word_action "x") in
	let upper = Word (snd (word_action "X"),[||]) in
	let longest = Hashtbl.fold (fun name _ n -> max n (String.length name)) keywords 0 in
	let rows = Array.make_matrix 26 (longest + 1) [] in
	Hashtbl.iter (fun name _ ->
		let row = rows.(Char.code name.[0] - Char.code 'a') in
		let i = String.length name in
		let t,action = word_action name in
		row.(i) <- (name,t,action) :: row.(i)
	) keywords;
	Array.init 256 (fun i ->
		match Char.chr i with
		| 'a'..'z' -> Word (lower,rows.(i - Char.code 'a'))
		| 'A'..'Z' -> upper
		| ' ' | '\t' -> Skip
		| '\n' | '\r' -> Newline
		| ';' -> Emit Semicolon
		| ':' -> Emit DblDot
		| ',' -> Emit Comma
		| '[' -> Emit BkOpen
		| ']' -> Emit BkClose
		| '{' -> Emit BrOpen
		| '}' -> Emit BrClose
		| '(' -> Emit POpen
		| ')' -> Emit PClose
		| '@' -> Emit At
		| '>' -> Emit (Binop OpGt)
		| _ -> Read
	)

let is_word_char = Array.init 256 (fun i ->
	match Char.chr i with
	| 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' -> true
	| _ -> false
)

let rec word_end text limit i =
	if i < limit && Array.unsafe_get is_word_char (Char.code (String.unsafe_get text i)) then
		word_end text limit (i + 1)
	else
		i

(* The first byte and length have already been checked by the table lookup. *)
let rec matches_keyword text start name i =
	i = 0 || (String.unsafe_get text (start + i) = String.unsafe_get name i && matches_keyword text start name (i - 1))

let rec word lexbuf text start length action = function
	| [] ->
		mark lexbuf action;
		Const (Ident (String.sub text start length))
	| (name,t,keyword_action) :: rest ->
		if matches_keyword text start name (length - 1) then begin
			mark lexbuf keyword_action;
			t
		end else
			word lexbuf text start length action rest

let rec token lexbuf =
	match lexbuf with
	| Source b when b.byte < b.length ->
		let i = b.byte in
		let c = String.unsafe_get b.text i in
		(match Array.unsafe_get token_actions (Char.code c) with
		| Skip ->
			b.byte <- i + 1;
			token lexbuf
		| Newline ->
			let next = i + 1 in
			b.byte <- (if c = '\r' && next < b.length && String.unsafe_get b.text next = '\n' then next + 1 else next);
			add_line !cur (b.byte + b.offset);
			token lexbuf
		| Emit t ->
			let p = i + b.offset in
			b.start_byte <- i;
			b.start <- p;
			b.marked_byte <- i;
			b.marked_offset <- b.offset;
			b.action <- -1;
			b.byte <- i + 1;
			mk_tok t p (p + 1)
		| Word (action,row) ->
			(* word sets the accepting mark at the end of the identifier. *)
			let p = i + b.offset in
			b.start_byte <- i;
			b.start <- p;
			let last = word_end b.text b.length (i + 1) in
			b.byte <- last;
			let len = last - i in
			let names = if len < Array.length row then row.(len) else [] in
			mk_tok (word lexbuf b.text i len action names) p (p + len)
		| Read -> read_token lexbuf)
	| _ -> read_token lexbuf

let rec sharp_token lexbuf =
	match%sedlex lexbuf with
	| sharp_ident -> mk_ident lexbuf
	| Plus (Chars " \t") -> sharp_token lexbuf
	| "\r\n" -> newline lexbuf; sharp_token lexbuf
	| '\n' | '\r' -> newline lexbuf; sharp_token lexbuf
	| "/*" ->
		reset();
		let pmin = lexeme_start lexbuf in
		ignore(try comment lexbuf with Exit -> error Unclosed_comment pmin);
		sharp_token lexbuf
	| _ -> token lexbuf

let lex_xml p lexbuf =
	let name,pmin = match%sedlex lexbuf with
	| xml_name -> lexeme lexbuf,lexeme_start lexbuf
	| _ -> invalid_char lexbuf
	in
	if p + 1 <> pmin then invalid_char lexbuf;
	Buffer.add_string buf ("<" ^ name);
	let open_tag = "<" ^ name in
	let close_tag = "</" ^ name ^ ">" in
	let ctx = {
		open_tag = open_tag;
		close_tag = close_tag;
		lexbuf = lexbuf;
	} in
	try
		not_xml ctx 0 (name <> "") (* don't allow self-closing fragments *)
	with Exit ->
		error Unterminated_markup p

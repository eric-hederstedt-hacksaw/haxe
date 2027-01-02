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
open Extlib_leftovers
open Globals
open Ast
open Type
open Common

type sourcemap = {
	sources : (string) DynArray.t;
	sources_hash : (string, int * Lexer.lexer_file) Hashtbl.t;
	mutable last_source : (string * (int * Lexer.lexer_file)) option;
	mappings : Rbuffer.t;
	mapping_buf : bytes;
	mutable mapping_pos : int;

	mutable source_last_pos : sourcemap_pos;
	mutable print_comma : bool;
	mutable output_last_col : int;
	mutable output_current_col : int;
	mutable current_expr : sourcemap_pos;
}

and sourcemap_pos = {
	file : int;
	source : pos;
	line : int;
	col : int;
}

(* Only expressions with non-negative source offsets can establish a mapping. *)
let unmapped = { file = 0; source = null_pos; line = 0; col = 0 }

type ctx = {
	com : Common.context;
	buf : Rbuffer.t;
	mutable chan : out_channel option;
	packages : (string list,unit) Hashtbl.t;
	paths : (path * string) option array;
	smap : sourcemap option;
	js_modern : bool;
	js_flatten : bool;
	has_resolveClass : bool;
	has_interface_check : bool;
	es_version : int;
	mutable current : tclass;
	mutable statics : (tclass * tclass_field * texpr) list;
	mutable inits : texpr list;
	mutable tabs : string;
	mutable in_value : tvar option;
	mutable in_loop : bool;
	mutable id_counter : int;
	mutable open_values : int;
	mutable recording : string list option;
	mutable type_accessor : module_type -> string;
	mutable separator : bool;
	mutable found_expose : bool;
	mutable catch_vars : texpr list;
	mutable deprecation_context : DeprecationCheck.deprecation_context;
	log_type : module_type Lazy.t;
	mutable snapshots : string array;
}

type object_store = {
	os_name : string;
	mutable os_fields : object_store list;
}

let process_expose meta f_default f =
	try
		let (_, args, pos) = Meta.get Meta.Expose meta in
		match args with
		| [ EConst (String(s,_)), _ ] -> f s
		| [] -> f (f_default ())
		| _ -> abort "Invalid @:expose parameters" pos
	with Not_found ->
		()

let dot_path = s_type_path

(* Cache the spelling of the path, not the declaration: @:native and
   abstract implementations can change which path is used. *)
let s_path ctx ((_,name) as path) =
	let i = Hashtbl.hash name land (Array.length ctx.paths - 1) in
	match ctx.paths.(i) with
	| Some (p,s) when p == path -> s
	| _ ->
		let s = if ctx.js_flatten then Path.flat_path path else dot_path path in
		ctx.paths.(i) <- Some (path,s);
		s

(* Both keyword sets are small. Index nonempty names by length and
   initial, and check the full spelling only in occupied buckets. *)
module Keywords = struct
	let create n = Array.make n []
	let reset h = Array.fill h 0 (Array.length h) []
	let slot h s =
		((String.length s lsl 5) lxor Char.code s.[0]) land (Array.length h - 1)

	let rec contains s = function
		| [] -> false
		| x :: xs -> String.equal s x || contains s xs

	let mem h s = contains s h.(slot h s)
	let add h s =
		let i = slot h s in
		if not (contains s h.(i)) then h.(i) <- s :: h.(i)
end

let kwds = Keywords.create 512
let is_keyword s = String.length s >= 2 && Keywords.mem kwds s

let es3kwds = [
	"abstract"; "boolean"; "break"; "byte"; "case"; "catch"; "char"; "class"; "const"; "continue";
	"debugger"; "default"; "delete"; "do"; "double"; "else"; "enum"; "export"; "extends"; "false"; "final";
	"finally"; "float"; "for"; "function"; "goto"; "if"; "implements"; "import"; "in"; "instanceof"; "int";
	"interface"; "long"; "native"; "new"; "null"; "package"; "private"; "protected";
	"public"; "return"; "short"; "static"; "super"; "switch"; "synchronized"; "this"; "throw"; "throws";
	"transient"; "true"; "try"; "typeof"; "var"; "void"; "volatile"; "while"; "with"
]

let es5kwds = [
	"arguments"; "break"; "case"; "catch"; "class"; "const"; "continue";
	"debugger"; "default"; "delete"; "do"; "else"; "enum"; "eval"; "export"; "extends"; "false";
	"finally"; "for"; "function"; "if"; "implements"; "import"; "in"; "instanceof";
	"interface"; "let"; "new"; "null"; "package"; "private"; "protected";
	"public"; "return"; "static"; "super"; "switch"; "this"; "throw";
	"true"; "try"; "typeof"; "var"; "void"; "while"; "with"; "yield"
]

let modern_keywords = ref false

let setup_kwds com =
	Keywords.reset kwds;
	let es_version = get_es_version com in
	modern_keywords := es_version >= 5;
	let lst = if es_version >= 5 then es5kwds else es3kwds in
	List.iter (Keywords.add kwds) lst

(* Identifiers Haxe reserves to make the JS output cleaner. These can still be used in untyped code (TLocal),
   but are escaped upon declaration. *)
let kwds2 =
	let h = Keywords.create 256 in
	List.iter (Keywords.add h) [
		(* https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects *)
		"Infinity"; "NaN"; "decodeURI"; "decodeURIComponent"; "encodeURI"; "encodeURIComponent";
		"escape"; "eval"; "isFinite"; "isNaN"; "parseFloat"; "parseInt"; "undefined"; "unescape";

		"JSON"; "Number"; "Object"; "console"; "window"; "require";
	];
	h

let valid_js_ident s =
	String.length s > 0 && try
		for i = 0 to String.length s - 1 do
			match String.unsafe_get s i with
			| 'a'..'z' | 'A'..'Z' | '$' | '_' -> ()
			| '0'..'9' when i > 0 -> ()
			| _ -> raise Exit
		done;
		true
	with Exit ->
		false

let bracket_field s = "[\"" ^ s ^ "\"]"
let field s = if valid_js_ident s then "." ^ s else bracket_field s
let ident s = if is_keyword s then "$" ^ s else s
let needs_rename n = String.length n >= 3 && Keywords.mem kwds2 n
let check_var_declaration v = if needs_rename v.v_name then v.v_name <- "$" ^ v.v_name

let anon_field s = if is_keyword s || not (valid_js_ident s) then "'" ^ s ^ "'" else s
let static_field_name ctx c f =
	let s = f.cf_name in
	match s with
	| "length" | "name" when not (has_class_flag c CExtern) || Meta.has Meta.HxGen c.cl_meta ->
		(match f.cf_kind with
		| Method _ when ctx.es_version >= 6 ->
			s
		| _ ->
			"$" ^ s)
	| _ -> s

let static_field ctx c f =
	field (static_field_name ctx c f)

let module_field m f =
	try
		fst (TypeloadCheck.get_native_name f.cf_meta)
	with Not_found ->
		Path.flat_path m.m_path ^ "_" ^ f.cf_name

let module_field_expose_path mpath f =
	try
		fst (TypeloadCheck.get_native_name f.cf_meta)
	with Not_found ->
		(dot_path mpath) ^ "." ^ f.cf_name

let has_feature ctx = Common.has_feature ctx.com
let add_feature ctx name =
	Common.add_feature ctx.com name;
	match ctx.recording with
	| None -> ()
	| Some names -> ctx.recording <- Some (name :: names)

let unsupported p = abort "This expression cannot be compiled to Javascript" p

let base64_digits = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

(* Copy a completed window into the rope; no slices of the scratch
   array survive the call to add_substring. *)
let flush_mappings smap =
	Rbuffer.add_substring smap.mappings (Bytes.unsafe_to_string smap.mapping_buf) 0 smap.mapping_pos;
	smap.mapping_pos <- 0

let write_mapping_break smap =
	if smap.mapping_pos = Bytes.length smap.mapping_buf then flush_mappings smap;
	Bytes.set smap.mapping_buf smap.mapping_pos ';';
	smap.mapping_pos <- smap.mapping_pos + 1

let rec write_vlq buf i vlq =
	let digit = vlq land 31 in
	let next = vlq asr 5 in
	if next > 0 then begin
		Bytes.unsafe_set buf i (String.unsafe_get base64_digits (digit lor 32));
		write_vlq buf (i + 1) next
	end else begin
		Bytes.unsafe_set buf i (String.unsafe_get base64_digits digit);
		i + 1
	end

let single_digits = "fdbZXVTRPNLJHFDACEGIKMOQSUWYace"

let[@inline never] write_delta buf i number =
	if number >= -15 && number <= 15 then begin
		Bytes.unsafe_set buf i (String.unsafe_get single_digits (number + 15));
		i + 1
	end else
		write_vlq buf i (if number < 0 then ((-number) lsl 1) + 1 else number lsl 1)

(* For deltas -256 through 255, the low two bytes hold the digits
   and the high bits hold the length. Store only the low 16 bits.
   The next write overwrites the unused byte of a single digit. *)
let short_vlqs = Array.init 512 (fun j ->
	let n = j - 256 in
	let vlq = if n < 0 then ((-n) lsl 1) + 1 else n lsl 1 in
	let digit i = Char.code base64_digits.[i] in
	if vlq < 32 then (1 lsl 16) lor digit vlq
	else (2 lsl 16) lor (digit (vlq lsr 5) lsl 8) lor digit (32 lor (vlq land 31))
)

let[@inline] write_short_vlq buf i j =
	let code = Array.unsafe_get short_vlqs j in
	Bytes.set_uint16_le buf i code;
	i + (code lsr 16)

let encode_mapping smap pos =
	(* Four OCaml ints take at most 4 * 13 digits plus a comma. *)
	let buf = smap.mapping_buf in
	if smap.mapping_pos > Bytes.length buf - 53 then flush_mappings smap;
	let i = smap.mapping_pos in
	let i = if smap.print_comma then begin
		Bytes.unsafe_set buf i ',';
		i + 1
	end else begin
		smap.print_comma <- true;
		i
	end in
	let last = smap.source_last_pos in
	let a = smap.output_current_col - smap.output_last_col and b = pos.file - last.file in
	let c = pos.line - last.line and d = pos.col - last.col in
	smap.mapping_pos <- (if ((a + 256) lor (b + 256) lor (c + 256) lor (d + 256)) lsr 9 = 0 then begin
		let i = write_short_vlq buf i (a + 256) in
		let i = write_short_vlq buf i (b + 256) in
		let i = write_short_vlq buf i (c + 256) in
		write_short_vlq buf i (d + 256)
	end else begin
		let i = write_delta buf i a in
		let i = write_delta buf i b in
		let i = write_delta buf i c in
		write_delta buf i d
	end);
	smap.source_last_pos <- pos;
	smap.output_last_col <- smap.output_current_col

let add_source_mapping smap pos =
	let file,lines = match smap.last_source with
		| Some (name,source) when name == pos.pfile -> source
		| _ ->
			let source = try Hashtbl.find smap.sources_hash pos.pfile with Not_found ->
				let source = DynArray.length smap.sources,Lexer.find_file pos.pfile in
				Hashtbl.add smap.sources_hash pos.pfile source;
				DynArray.add smap.sources pos.pfile;
				source
			in
			smap.last_source <- Some (pos.pfile,source);
			source
	in

	let last = smap.source_last_pos in
	(* Generated subexpressions often have exactly the enclosing position.
	   Distinct offsets can still share coordinates after a #line directive. *)
	if last.file <> file || last.source.pmin <> pos.pmin then begin
		let line,col = Lexer.find_line pos.pmin lines in
		let line = line - 1 in
		if last.file <> file || last.line <> line || last.col <> col then begin
			let pos = {file;source = pos;line;col} in
			smap.current_expr <- pos;
			encode_mapping smap pos
		end
	end

(* Return the enclosing mapping directly instead of allocating a closure to restore it. *)
let add_mapping ctx e =
	match ctx.smap with
	| None -> unmapped
	| Some smap ->
		let old = smap.current_expr in
		if e.epos != smap.source_last_pos.source && e.epos.pmin >= 0 then add_source_mapping smap e.epos;
		old

let restore_mapping ctx old =
	match ctx.smap with
	| Some smap when smap.current_expr != old -> smap.current_expr <- old
	| _ -> ()

let start_mapped_line smap =
	write_mapping_break smap;
	smap.output_last_col <- 0;
	smap.output_current_col <- 0;
	smap.print_comma <- false;
	if smap.current_expr != unmapped then encode_mapping smap smap.current_expr

external find_newline : string -> bool = "haxe_find_newline" [@@noalloc]

let rec scan_newlines smap str from =
	match String.index_from_opt str from '\n' with
	| None ->
		smap.output_current_col <- smap.output_current_col + (String.length str - from)
	| Some i ->
		start_mapped_line smap;
		scan_newlines smap str (i + 1)

let handle_newlines ctx str =
	match ctx.smap with
	| None -> ()
	| Some smap ->
		if find_newline str then scan_newlines smap str 0
		else smap.output_current_col <- smap.output_current_col + String.length str

let flush ctx =
	let chan =
		match ctx.chan with
		| Some chan -> chan
		| None ->
			let chan = open_out_bin ctx.com.file in
			ctx.chan <- Some chan;
			chan
	in
	Rbuffer.output_buffer chan ctx.buf;
	Rbuffer.clear ctx.buf

let advance_column ctx n =
	match ctx.smap with
	| None -> ()
	| Some smap -> smap.output_current_col <- smap.output_current_col + n

let spr ctx s =
	ctx.separator <- false;
	if String.length s = 1 && s.[0] <> '\n' then begin
		Rbuffer.add_char ctx.buf s.[0];
		advance_column ctx 1
	end else begin
		handle_newlines ctx s;
		Rbuffer.add_string ctx.buf s
	end

(* Fixed tokens never span lines. Keep dynamic strings on spr. *)
let spr_token ctx s =
	ctx.separator <- false;
	advance_column ctx (String.length s);
	Rbuffer.add_string ctx.buf s

(* These tokens cannot contain line breaks. Write them without concatenating
   the surrounding punctuation or scanning the identifier a second time. *)
let spr_delimited ctx c s =
	ctx.separator <- false;
	Rbuffer.add_delimited ctx.buf c s;
	advance_column ctx (String.length s + 2)

let spr_field ctx s =
	if valid_js_ident s then begin
		ctx.separator <- false;
		Rbuffer.add_prefixed ctx.buf '.' s;
		advance_column ctx (String.length s + 1)
	end else
		spr ctx (bracket_field s)

let print ctx =
	ctx.separator <- false;
	Printf.kprintf (fun s -> begin
		handle_newlines ctx s;
		Rbuffer.add_string ctx.buf s
	end)

(* Derive the byte expansions from the ordinary string escaper. The first 1280
   bytes store four bytes per character followed by the lengths minus one. *)
let source_escapes = lazy (
	let table = Bytes.make 5632 '\000' in
	for i = 0 to 255 do
		let s = StringHelper.s_escape (String.make 1 (Char.chr i)) in
		let n = String.length s in
		assert (n > 0 && n <= 4);
		Bytes.blit_string s 0 table (4 * i) n;
		Bytes.set table (1024 + i) (Char.chr (n - 1))
	done;
	(* For each set of escaped bytes in a group of eight, record the
	   extra length and indices to copy. Lane 8 supplies backslashes. *)
	for mask = 0 to 255 do
		let base = 1536 + 16 * mask in
		let pos = ref 0 in
		for i = 0 to 7 do
			if mask land (1 lsl i) <> 0 then begin
				Bytes.set table (base + !pos) '\008';
				incr pos
			end;
			Bytes.set table (base + !pos) (Char.chr i);
			incr pos
		done;
		Bytes.set table (1280 + mask) (Char.chr (!pos - 8))
	done;
	Bytes.unsafe_to_string table
)

external escape_source_chunk : bytes -> int -> string -> bytes -> int = "haxe_escape_source_chunk" [@@noalloc]

(* Compare a partial input buffer against an already read source without
   allocating a new string for every cache hit. *)
external same_chunk : bytes -> string -> int -> int -> bool = "haxe_same_chunk" [@@noalloc]

let write_mappings ctx smap =
	let basefile = Filename.basename ctx.com.file in
	print ctx "\n//# sourceMappingURL=%s.map" (url_encode_s basefile);
	let channel = open_out_bin (ctx.com.file ^ ".map") in
	let sources = DynArray.to_list smap.sources in
	let to_url file =
		ExtString.String.map (fun c -> if c == '\\' then '/' else c) (Path.get_full_path file)
	in
	output_string channel "{\n";
	output_string channel "\"version\":3,\n";
	output_string channel ("\"file\":\"" ^ (String.concat "\\\\" (ExtString.String.nsplit basefile "\\")) ^ "\",\n");
	output_string channel ("\"sourceRoot\":\"\",\n");
	output_string channel ("\"sources\":[" ^
		(String.concat "," (List.map (fun s -> "\"file:///" ^ to_url s ^ "\"") sources)) ^
		"],\n");
	if Common.defined ctx.com Define.SourceMapContent then begin
		(* Reuse the read and escape buffers across sources. Only write a
		   source after reading it successfully, so errors still emit null. *)
		let chunk = Bytes.create 16384 in
		let content = Buffer.create 16384 in
		(* On repeated compilations compare the actual bytes, including files
		   supplied by macro positions that aren't tracked by the server. *)
		let cache =
			if ctx.com.compilation_step > 1 then Some (ctx.com.cs#start_source_map (List.length sources))
			else None
		in
		let scratch = if cache = None then Bytes.create (4 * Bytes.length chunk) else Bytes.empty in
		let rec read ch =
			let n = input ch chunk 0 (Bytes.length chunk) in
			if n > 0 then begin
				(match cache with
				| None ->
					let n = escape_source_chunk chunk n (Lazy.force source_escapes) scratch in
					if n < 0 then assert false;
					Buffer.add_subbytes content scratch 0 n
				| Some _ -> Buffer.add_subbytes content chunk 0 n);
				read ch
			end
		in
		let rec compare_source ch raw offset =
			let n = input ch chunk 0 (Bytes.length chunk) in
			if n = 0 then begin
				if offset = String.length raw then raw else String.sub raw 0 offset
			end else if same_chunk chunk raw offset n then
				compare_source ch raw (offset + n)
			else begin
				Buffer.add_substring content raw 0 offset;
				Buffer.add_subbytes content chunk 0 n;
				read ch;
				Buffer.contents content
			end
		in
		let cache_scratch = lazy (Bytes.create (4 * Bytes.length chunk)) in
		(* Only escape changed sources, after the read and close have both
		   succeeded. Every escape expands its input, so an unchanged length
		   means we can keep the raw string itself. *)
		let escape_cached raw =
			let scratch = Lazy.force cache_scratch in
			let table = Lazy.force source_escapes in
			let len = String.length raw in
			if len <= Bytes.length scratch / 4 then begin
				let n = escape_source_chunk (Bytes.unsafe_of_string raw) len table scratch in
				if n < 0 then assert false;
				if n = len then raw else Bytes.sub_string scratch 0 n
			end else begin
				Buffer.clear content;
				let rec append offset =
					let size = min (Bytes.length chunk) (len - offset) in
					Bytes.blit_string raw offset chunk 0 size;
					let n = escape_source_chunk chunk size table scratch in
					if n < 0 then assert false;
					Buffer.add_subbytes content scratch 0 n;
					if offset + size < len then append (offset + size)
				in
				append 0;
				if Buffer.length content = len then raw else Buffer.contents content
			end
		in
		let read_source file =
			Buffer.clear content;
			let ch = open_in_bin file in
			let close () = close_in ch in
			match cache with
			| None ->
				Std.finally close read ch;
				None
			| Some (previous,current) ->
				let ((old,_) as entry) = try Hashtbl.find previous file with Not_found -> "","" in
				let raw = Std.finally close (fun ch -> compare_source ch old 0) ch in
				let entry = if old == raw then entry else raw,escape_cached raw in
				Hashtbl.add current file entry;
				Some (snd entry)
		in
		output_string channel "\"sourcesContent\":[";
		List.iteri (fun i s ->
			if i > 0 then output_char channel ',';
			match read_source s with
			| source ->
				output_char channel '"';
				(match source with
				| None -> Buffer.output_buffer channel content
				| Some s -> output_string channel s);
				output_char channel '"'
			| exception _ -> output_string channel "null"
		) sources;
		output_string channel "],\n";
	end;
	output_string channel "\"names\":[],\n";
	output_string channel "\"mappings\":\"";
	flush_mappings smap;
	Rbuffer.output_buffer channel smap.mappings;
	output_string channel "\"\n";
	output_string channel "}";
	close_out channel

(* Indentation contains only tabs. Emit it directly and account for the
   new line once, without formatting and scanning a temporary string. *)
let start_line ctx =
	ctx.separator <- false;
	Rbuffer.add_prefixed ctx.buf '\n' ctx.tabs;
	match ctx.smap with
	| None -> ()
	| Some smap ->
		start_mapped_line smap;
		smap.output_current_col <- String.length ctx.tabs

let newline ctx =
	(match Rbuffer.last ctx.buf with
	| '}' | '{' | ':' | ';' when not ctx.separator -> ()
	| _ -> Rbuffer.add_char ctx.buf ';');
	start_line ctx

let newprop ctx =
	let comma = Rbuffer.last ctx.buf <> '{' in
	start_line ctx;
	if comma then spr ctx ","

let semicolon ctx =
	match Rbuffer.last ctx.buf with
	| '}' when not ctx.separator -> ()
	| _ -> spr ctx ";"

let rec concat ctx s f = function
	| [] -> ()
	| [x] -> f x
	| x :: l ->
		f x;
		spr ctx s;
		concat ctx s f l

(**
	Produce expressions to declare arguments of a function with `Rest<T>` trailing argument.
	Used for ES5 and older standards, which don't support "rest parameters" syntax.
	`args` is a list of explicitly defined arguments.
	`rest_arg` is the argument of `Rest<T>` type.

	This implementation copies rest arguments into a new array in a loop.
	It's the only way to avoid disabling javascript VM optimizations of functions
	with rest arguments.
*)
let declare_rest_args_legacy com offset rest_arg =
	let i = string_of_int offset in
	let new_array = mk (TIdent ("new Array($l>" ^ i ^ "?$l-"^ i ^":0)")) t_dynamic rest_arg.v_pos
	and populate = mk (TIdent ("for(var $i=" ^ i ^ ";$i<$l;++$i){" ^ (ident rest_arg.v_name) ^ "[$i-" ^ i ^ "]=arguments[$i];}")) com.basic.tvoid rest_arg.v_pos
	in
	[
		mk (TIdent ("var $l=arguments.length")) com.basic.tvoid rest_arg.v_pos;
		mk (TVar (rest_arg,Some new_array)) com.basic.tvoid rest_arg.v_pos;
		populate
	]

let fun_block ctx f p =
	let e = List.fold_left (fun e (a,c) ->
		match c with
		| None | Some {eexpr = TConst TNull} -> e
		| Some c -> Type.concat (Texpr.set_default ctx.com.basic a c p) e
	) f.tf_expr f.tf_args in
	e

(* Most nested blocks can reuse the same immutable indentation. *)
let indentation = Array.init 17 (fun n -> String.make n '\t')

let open_block ctx =
	let oldt = ctx.tabs in
	let depth = String.length oldt + 1 in
	ctx.tabs <- (if depth < Array.length indentation then indentation.(depth) else "\t" ^ oldt);
	(fun() -> ctx.tabs <- oldt)

let rec needs_switch_break e =
	match e.eexpr with
	| TBlock [] -> true
	| TBlock el -> needs_switch_break (List.hd (List.rev el))
	| TMeta ((Meta.LoopLabel,_,_), {eexpr = TBreak})
	| TContinue | TReturn _ | TThrow _ -> false
	| _ -> true

let this ctx = match ctx.in_value with None -> "this" | Some _ -> "$this"

let is_iterator_field_access fa = match field_name fa with
	| "iterator" | "keyValueIterator" -> true
	| _ -> false

let is_dynamic_iterator ctx e =
	let check x =
		let rec loop t = match follow t with
			| TInst ({ cl_path = [],"Array" },_)
			| TInst ({ cl_kind = KTypeParameter _}, _)
			| TAnon _
			| TDynamic _
			| TMono _ ->
				true
			| TAbstract(a,tl) when not (Meta.has Meta.CoreType a.a_meta) ->
				loop (Abstract.get_underlying_type a tl)
			| _ -> false
		in
		has_feature ctx "haxe.iterators.ArrayIterator.*" && loop x.etype
	in
	match e.eexpr with
	| TField (x,f) when is_iterator_field_access f -> check x
	| _ ->
		false

let rec write_digits buf n =
	let len = if n < 10 then 0 else write_digits buf (n / 10) in
	Rbuffer.add_char buf (Char.chr (Char.code '0' + n mod 10));
	len + 1

let spr_int ctx i =
	(* The magnitude of Int32.min_int must fit in a native OCaml int. *)
	if Sys.word_size <> 64 then
		spr ctx (Int32.to_string i)
	else begin
		ctx.separator <- false;
		let n = Int32.to_int i in
		if n < 0 then Rbuffer.add_char ctx.buf '-';
		let len = write_digits ctx.buf (abs n) in
		advance_column ctx (if n < 0 then len + 1 else len)
	end

let gen_constant ctx p = function
	| TInt i -> spr_int ctx i
	| TFloat s -> spr ctx s
	| TString s -> spr_delimited ctx '"' (StringHelper.s_escape s)
	| TBool b -> spr_token ctx (if b then "true" else "false")
	| TNull -> spr_token ctx "null"
	| TThis -> spr_token ctx (this ctx)
	| TSuper -> assert (ctx.es_version >= 6); spr_token ctx "super"

let print_deprecation_message = DeprecationCheck.warn_deprecation

let is_code_injection_function e =
	match e.eexpr with
	| TIdent "__js__"
	| TField (_, FStatic ({ cl_path = ["js"],"Syntax" }, { cf_name = "code" | "plainCode" }))
		-> true
	| _ ->
		false

let var ctx =
	if ctx.es_version >= 6 then "let" else "var"

(**
	Returns `(needs_apply,element_list)` tuple where `needs_apply` indicates if
	a call should be generated as `<function>.apply(<this>, element_list)` instead
	of `<function>(el)`.

	If `add_null_context` is provided then `element_list` will have `null` as the
	first expr if needed.
*)
let apply_args ?(add_null_context=false) ctx el =
	if ctx.es_version < 6 && el <> [] then
		match (ExtList.List.last el).eexpr with
		| TUnop (Spread,Ast.Prefix,rest) when not add_null_context && List.tl el = [] ->
			true,[rest]
		| TUnop (Spread,Ast.Prefix,rest) ->
			(* [arg1, arg2, ..., argN].concat(rest) *)
			let args = List.rev (List.tl (List.rev el)) in
			let args = if add_null_context then null t_dynamic null_pos :: args else args in
			let arr = mk (TArrayDecl args) t_dynamic null_pos in
			let concat = mk (TField (arr, FDynamic "concat")) t_dynamic null_pos in
			true,[mk (TCall (concat, [rest])) t_dynamic null_pos]
		| _ ->
			false,el
	else
		false,el

external prefetch_js_block : texpr list -> unit = "haxe_prefetch_js_block" [@@noalloc]

let rec gen_call ctx e el in_value =
	let apply,el = apply_args ctx el in
	match e.eexpr , el with
	| TConst TSuper , params when ctx.es_version < 6 ->
		(match ctx.current.cl_super with
		| None -> abort "Missing api.setCurrentClass" e.epos
		| Some (c,_) ->
			let call = if apply then "apply" else "call" in
			print ctx "%s.%s(%s" (ctx.type_accessor (TClassDecl c)) call (this ctx);
			List.iter (fun p -> print ctx ","; gen_value ctx p) params;
			spr ctx ")";
		);
	| TField ({ eexpr = TConst TSuper },f) , params when ctx.es_version < 6 ->
		(match ctx.current.cl_super with
		| None -> abort "Missing api.setCurrentClass" e.epos
		| Some (c,_) ->
			let name = field_name f in
			let call = if apply then "apply" else "call" in
			print ctx "%s.prototype%s.%s(%s" (ctx.type_accessor (TClassDecl c)) (field name) call (this ctx);
			List.iter (fun p -> print ctx ","; gen_value ctx p) params;
			spr ctx ")";
		);
	| TCall (x,_) , el when not (is_code_injection_function x) ->
		if apply then
			gen_call_with_apply ctx e el
		else begin
			spr ctx "(";
			gen_value ctx e;
			spr ctx ")";
			spr ctx "(";
			concat ctx "," (gen_value ctx) el;
			spr ctx ")";
		end
	| TField (_, FStatic ({ cl_path = ["js"],"Syntax" }, { cf_name = meth })), args ->
		gen_syntax ctx meth args e.epos
	| TField (_, FStatic ({ cl_path = ["js"],"Lib" }, { cf_name = "rethrow" })), [] ->
		(match ctx.catch_vars with
			| e :: _ ->
				spr ctx "throw ";
				gen_value ctx e
			| _ ->
				abort "js.Lib.rethrow can only be called inside a catch block" e.epos
		)
	| TField (_, FStatic ({ cl_path = ["js"],"Lib" }, { cf_name = "getOriginalException" })), [] ->
		(match ctx.catch_vars with
			| e :: _ ->
				gen_value ctx e
			| _ ->
				abort "js.Lib.getOriginalException can only be called inside a catch block" e.epos
		)
	| TIdent "__new__", args ->
		print_deprecation_message ctx.deprecation_context "__new__ is deprecated, use js.Syntax.construct instead" e.epos;
		gen_syntax ctx "construct" args e.epos
	| TIdent "__js__", args ->
		print_deprecation_message ctx.deprecation_context "__js__ is deprecated, use js.Syntax.code instead" e.epos;
		gen_syntax ctx "code" args e.epos
	| TIdent "__instanceof__",  args ->
		print_deprecation_message ctx.deprecation_context "__instanceof__ is deprecated, use js.Syntax.instanceof instead" e.epos;
		gen_syntax ctx "instanceof" args e.epos
	| TIdent "__typeof__",  args ->
		print_deprecation_message ctx.deprecation_context "__typeof__ is deprecated, use js.Syntax.typeof instead" e.epos;
		gen_syntax ctx "typeof" args e.epos
	| TIdent "__strict_eq__" , args ->
		print_deprecation_message ctx.deprecation_context "__strict_eq__ is deprecated, use js.Syntax.strictEq instead" e.epos;
		gen_syntax ctx "strictEq" args e.epos
	| TIdent "__strict_neq__" , args ->
		print_deprecation_message ctx.deprecation_context "__strict_neq__ is deprecated, use js.Syntax.strictNeq instead" e.epos;
		gen_syntax ctx "strictNeq" args e.epos
	| TIdent "__define_feature__", [_;e] ->
		gen_expr ctx e
	| TIdent "__feature__", { eexpr = TConst (TString f) } :: eif :: eelse ->
		(if has_feature ctx f then
			gen_value ctx eif
		else match eelse with
			| [] -> ()
			| e :: _ -> gen_value ctx e)
	| TIdent "__resources__", [] ->
		spr ctx "[";
		concat ctx "," (fun (name,data) ->
			spr ctx "{ ";
			spr ctx "name : ";
			gen_constant ctx e.epos (TString name);
			spr ctx ", data : ";
			gen_constant ctx e.epos (TString (Codegen.bytes_serialize data));
			spr ctx "}"
		) (Hashtbl.fold (fun name data acc -> (name,data) :: acc) ctx.com.resources []);
		spr ctx "]";
	| TIdent "`trace", [e;infos] ->
		if has_feature ctx "haxe.Log.trace" then begin
			let t = (try Lazy.force ctx.log_type with _ -> die "" __LOC__) in
			spr ctx (ctx.type_accessor t);
			spr ctx ".trace(";
			gen_value ctx e;
			spr ctx ",";
			gen_value ctx infos;
			spr ctx ")";
		end else begin
			spr ctx "console.log(";
			(match infos.eexpr with
			| TObjectDecl (
				(("fileName",_,_) , { eexpr = (TConst (TString file)) }) ::
				(("lineNumber",_,_) , { eexpr = (TConst (TInt line)) }) :: _) ->
					print ctx "\"%s:%i:\"," file (Int32.to_int line)
			| _ ->
				());
			gen_value ctx e;
			spr ctx ")";
		end
	| TField (x,f), [] when field_name f = "iterator" && is_dynamic_iterator ctx e ->
		add_feature ctx "use.$getIterator";
		print ctx "$getIterator(";
		gen_value ctx x;
		print ctx ")";
	| TField (x,f), [] when field_name f = "keyValueIterator" && is_dynamic_iterator ctx e ->
		add_feature ctx "use.$getKeyValueIterator";
		print ctx "$getKeyValueIterator(";
		gen_value ctx x;
		print ctx ")";
	| _ ->
		if apply then
			gen_call_with_apply ctx e el
		else begin
			gen_value ctx e;
			spr ctx "(";
			concat ctx "," (gen_value ctx) el;
			spr ctx ")"
		end

and gen_call_with_apply ctx target args =
	(match args with
	| [_] -> ()
	| _ -> die ~p:target.epos "`args` for `gen_call_with_apply` must contain exactly one item" __LOC__
	);
	match target.eexpr with
	| TField (this, (FInstance (_,_,{ cf_name = field }) | FAnon { cf_name = field } | FDynamic field | FClosure (_,{ cf_name = field }))) ->
		add_feature ctx "thisForCallWithRestArgs";
		spr ctx "($_=";
		gen_value ctx this;
		spr ctx (",$_." ^ field ^ ".apply($_,");
		concat ctx "," (gen_value ctx) args;
		spr ctx "))"
	| _ ->
		gen_value ctx target;
		spr ctx ".apply(null,";
		concat ctx "," (gen_value ctx) args;
		spr ctx ")"

(*
	this wraps {} in parenthesis which is required to produce valid js code for field and array access to it.
	the case itself is very rare and most probably comes from redundant code fused by the analyzer,
	but we still have to support it.
*)
and add_objectdecl_parens e =
	let rec loop e = match e.eexpr with
		| TCast(e1,None) | TMeta(_,e1) -> loop e1 (* TODO: do we really want to lose these? *)
		| TObjectDecl _ -> {e with eexpr = TParenthesis e}
		| _ -> e
	in
	loop e

and gen_expr ctx e =
	let mapping = add_mapping ctx e in
	gen_expr_body ctx e;
	restore_mapping ctx mapping

(* gen_value already established the mapping for an ordinary expression. *)
and gen_expr_body ctx e =
	match e.eexpr with
	| TConst c -> gen_constant ctx e.epos c
	| TLocal v -> spr ctx (ident v.v_name)
	(*| TArray (e1,{ eexpr = TConst (TString s) }) when valid_js_ident s && (match e1.eexpr with TConst (TInt _|TFloat _) -> false | _ -> true) ->
		gen_value ctx (add_objectdecl_parens e1);
		spr ctx (field s)*)
	| TArray (e1,e2) ->
		gen_value ctx (add_objectdecl_parens e1);
		spr ctx "[";
		gen_value ctx e2;
		spr ctx "]";
	| TBinop (op,{ eexpr = TField (x,f) },e2) when is_iterator_field_access f ->
		gen_value ctx x;
		spr_field ctx (field_name f);
		spr_delimited ctx ' ' (Ast.s_binop op);
		gen_value ctx e2;
	| TBinop ((OpEq | OpNotEq) as op,{ eexpr = TField (x,(FClosure _ as f)) },{ eexpr = TConst TNull }) ->
		gen_value ctx x;
		spr_field ctx (field_name f);
		print ctx " %s null" (Ast.s_binop op)
	| TBinop ((OpEq | OpNotEq) as op,{ eexpr = TConst TNull },{ eexpr = TField (x,(FClosure _ as f)) }) ->
		print ctx "null %s " (Ast.s_binop op);
		gen_value ctx x;
		spr_field ctx (field_name f)
	| TBinop (op,e1,e2) ->
		gen_value ctx e1;
		spr_delimited ctx ' ' (Ast.s_binop op);
		gen_value ctx e2;
	| TField (x,f) when field_name f = "iterator" && is_dynamic_iterator ctx e ->
		add_feature ctx "use.$iterator";
		print ctx "$iterator(";
		gen_value ctx x;
		print ctx ")";
	| TField (x,f) when field_name f = "keyValueIterator" && is_dynamic_iterator ctx e ->
		add_feature ctx "use.$keyValueIterator";
		print ctx "$keyValueIterator(";
		gen_value ctx x;
		print ctx ")";
	(* Don't generate `$iterator(value)` for exprs like `value.iterator--` *)
	| TUnop (op,flag,({eexpr = TField (x,f)} as fe)) when is_iterator_field_access f && is_dynamic_iterator ctx fe ->
		(match flag with
			| Prefix ->
				spr_token ctx (Ast.s_unop op);
				gen_value ctx x;
				print ctx ".%s" (field_name f)
			| Postfix ->
				gen_value ctx x;
				print ctx ".%s" (field_name f);
				spr_token ctx (Ast.s_unop op))
	| TField (x,FClosure (Some ({cl_path=[],"Array"},_), {cf_name="push"})) ->
		(* see https://github.com/HaxeFoundation/haxe/issues/1997 *)
		add_feature ctx "use.$arrayPush";
		add_feature ctx "use.$bind";
		print ctx "$bind(";
		gen_value ctx x;
		print ctx ",$arrayPush)"
	| TField (x,FClosure (_,f)) ->
		add_feature ctx "use.$bind";
		(match x.eexpr with
		| TConst _ | TLocal _ ->
			print ctx "$bind(";
			gen_value ctx x;
			print ctx ",";
			gen_value ctx x;
			print ctx "%s)" (if Meta.has Meta.SelfCall f.cf_meta then "" else (field f.cf_name))
		| _ ->
			print ctx "($_=";
			gen_value ctx x;
			print ctx ",$bind($_,$_%s))" (if Meta.has Meta.SelfCall f.cf_meta then "" else (field f.cf_name)))
	| TEnumIndex x ->
		gen_value ctx x;
		if not (Common.defined ctx.com Define.JsEnumsAsArrays) then
		print ctx "._hx_index"
		else
		print ctx "[1]"
	| TEnumParameter (x,f,i) ->
		gen_value ctx x;
		if not (Common.defined ctx.com Define.JsEnumsAsArrays) then
			let fname = (match f.ef_type with TFun((args,_)) -> let fname,_,_ = List.nth args i in  fname | _ -> die "" __LOC__ ) in
			print ctx ".%s" (ident fname)
		else
			print ctx "[%i]" (i + 2)
	| TField (_, FStatic ({cl_path = [],""},f)) ->
		spr ctx f.cf_name;
	| TField (x, (FInstance(_,_,f) | FStatic(_,f) | FAnon(f))) when Meta.has Meta.SelfCall f.cf_meta ->
		gen_value ctx x;
	| TField (_,FStatic ({ cl_kind = KModuleFields m },f)) ->
		spr ctx (module_field m f)
	| TField (x,f) ->
		let rec skip e = match e.eexpr with
			| TCast(e1,None) | TMeta(_,e1) -> skip e1
			| TConst(TInt _ | TFloat _) | TObjectDecl _ -> {e with eexpr = TParenthesis e}
			| _ -> e
		in
		let x = skip x in
		gen_value ctx x;
		spr_field ctx (match f with FStatic(c,f) -> static_field_name ctx c f | _ -> field_name f)
	| TTypeExpr t ->
		spr ctx (ctx.type_accessor t)
	| TParenthesis e ->
		spr ctx "(";
		gen_value ctx e;
		spr ctx ")";
	| TMeta ((Meta.LoopLabel,[(EConst(Int (n, _)),_)],_), e) ->
		(match e.eexpr with
		| TWhile _ | TFor _ ->
			print ctx "_hx_loop%s: " n;
			gen_expr ctx e
		| TBreak ->
			print ctx "break _hx_loop%s" n;
		| _ -> die "" __LOC__)
	| TMeta (_,e) ->
		gen_expr ctx e
	| TReturn eo ->
		if ctx.in_value <> None then unsupported e.epos;
		(match eo with
		| None ->
			spr ctx "return"
		| Some e ->
			spr_token ctx "return ";
			gen_value ctx e);
	| TBreak ->
		if not ctx.in_loop then unsupported e.epos;
		spr ctx "break"
	| TContinue ->
		if not ctx.in_loop then unsupported e.epos;
		spr ctx "continue"
	| TBlock el ->
		spr ctx "{";
		let bend = open_block ctx in
		prefetch_js_block el;
		List.iter (gen_block_element ctx) el;
		bend();
		newline ctx;
		spr ctx "}";
	| TFunction f ->
		gen_function ctx f e.epos
	| TCall (e,el) ->
		gen_call ctx e el false
	| TArrayDecl el ->
		spr ctx "[";
		concat ctx "," (gen_value ctx) el;
		spr ctx "]"
	| TThrow e ->
		spr ctx "throw ";
		gen_value ctx e;
	| TVar (v,eo) ->
		spr_token ctx (if ctx.es_version >= 6 then "let " else "var ");
		check_var_declaration v;
		spr ctx (ident v.v_name);
		begin match eo with
			| None -> ()
			| Some e ->
				spr_token ctx " = ";
				gen_value ctx e
		end
	| TNew ({ cl_path = [],"Array" },_,[]) ->
		spr ctx "[]"
	| TNew (c,_,el) ->
		let apply,el = apply_args ~add_null_context:true ctx el in
		(match c.cl_constructor with
		| Some cf when Meta.has Meta.SelfCall cf.cf_meta -> ()
		| _ -> spr_token ctx (if apply then "(new" else "new "));
		let cls = ctx.type_accessor (TClassDecl c) in
		if apply then begin
			print ctx "(Function.prototype.bind.apply(%s," cls;
			concat ctx "," (gen_value ctx) el;
			print ctx ")))"
		end else begin
			spr ctx cls;
			spr ctx "(";
			concat ctx "," (gen_value ctx) el;
			spr ctx ")"
		end;
	| TIf (cond,e,eelse) ->
		spr_token ctx "if";
		gen_value ctx cond;
		spr ctx " ";
		gen_expr ctx (mk_block e);
		(match eelse with
		| None -> ()
		| Some e2 ->
			(match e.eexpr with
			| TObjectDecl _ -> ctx.separator <- false
			| _ -> ());
			semicolon ctx;
			spr_token ctx " else ";
			gen_expr ctx (match e2.eexpr with | TIf _ -> e2 | _ -> mk_block e2));
	| TUnop (op,Ast.Prefix,e) ->
		spr_token ctx (Ast.s_unop op);
		gen_value ctx e
	| TUnop (op,Ast.Postfix,e) ->
		gen_value ctx e;
		spr_token ctx (Ast.s_unop op)
	| TWhile (cond,e,Ast.NormalWhile) ->
		let old_in_loop = ctx.in_loop in
		ctx.in_loop <- true;
		spr ctx "while";
		gen_value ctx cond;
		spr ctx " ";
		gen_expr ctx e;
		ctx.in_loop <- old_in_loop
	| TWhile (cond,e,Ast.DoWhile) ->
		let old_in_loop = ctx.in_loop in
		ctx.in_loop <- true;
		spr ctx "do ";
		gen_expr ctx e;
		semicolon ctx;
		spr ctx " while";
		gen_value ctx cond;
		ctx.in_loop <- old_in_loop
	| TObjectDecl fields ->
		spr ctx "{ ";
		concat ctx ", " (fun ((f,_,qs),e) -> (match qs with
			| DoubleQuotes -> print ctx "\"%s\" : " (StringHelper.s_escape f);
			| NoQuotes -> print ctx "%s : " (anon_field f));
			gen_value ctx e
		) fields;
		spr ctx "}";
		ctx.separator <- true
	| TFor (v,it,e) ->
		check_var_declaration v;
		let old_in_loop = ctx.in_loop in
		ctx.in_loop <- true;
		let it = ident (match it.eexpr with
			| TLocal v -> v.v_name
			| _ ->
				let id = ctx.id_counter in
				ctx.id_counter <- ctx.id_counter + 1;
				let name = "$it" ^ string_of_int id in
				print ctx "%s %s = " (var ctx) name;
				gen_value ctx it;
				newline ctx;
				name
		) in
		print ctx "while( %s.hasNext() ) {" it;
		let bend = open_block ctx in
		newline ctx;
		print ctx "%s %s = %s.next()" (var ctx) (ident v.v_name) it;
		gen_block_element ctx e;
		bend();
		newline ctx;
		spr ctx "}";
		ctx.in_loop <- old_in_loop
	| TTry (etry,[(v,ecatch)]) ->
		spr ctx "try ";
		gen_expr ctx etry;
		check_var_declaration v;
		print ctx " catch( %s ) " v.v_name;
		ctx.catch_vars <- (mk (TLocal v) v.v_type v.v_pos) :: ctx.catch_vars;
		gen_expr ctx ecatch;
		ctx.catch_vars <- List.tl ctx.catch_vars
	| TTry _ ->
		abort "Unhandled try/catch, please report" e.epos
	| TSwitch (e,cases,def) ->
		spr ctx "switch";
		gen_value ctx e;
		spr ctx " {";
		newline ctx;
		List.iter (fun (el,e2) ->
			List.iter (fun e ->
				match e.eexpr with
				| TConst(c) when c = TNull ->
					spr ctx "case null: case undefined:";
				| _ ->
					spr ctx "case ";
					gen_value ctx e;
					spr ctx ":"
			) el;
			let bend = open_block ctx in
			gen_block_element ctx e2;
			if needs_switch_break e2 then begin
				newline ctx;
				print ctx "break";
			end;
			bend();
			newline ctx;
		) cases;
		(match def with
		| None -> ()
		| Some e ->
			spr ctx "default:";
			let bend = open_block ctx in
			gen_block_element ctx e;
			bend();
			newline ctx;
		);
		spr ctx "}"
	| TCast (e,None) ->
		gen_expr ctx e
	| TCast (e1,Some t) ->
		print ctx "%s.__cast(" (ctx.type_accessor (TClassDecl { null_class with cl_path = ["js"],"Boot" }));
		gen_value ctx e1;
		spr ctx " , ";
		spr ctx (ctx.type_accessor t);
		spr ctx ")"
	| TIdent s ->
		spr ctx s

and gen_function ?(keyword="function") ?emit ctx f pos =
	let old = ctx.in_value, ctx.in_loop in
	ctx.in_value <- None;
	ctx.in_loop <- false;
	let mk_non_rest_arg_names =
		List.map (fun (v,_) ->
			check_var_declaration v;
			ident v.v_name
		)
	in
	let f,args =
		match List.rev f.tf_args with
		| (v,None) :: args_rev when ExtType.is_rest (follow v.v_type) ->
			(* Use ES6 rest args syntax: `...arg` *)
			if ctx.es_version >= 6 then
				f, List.map (fun (a,_) ->
					check_var_declaration a;
					if a == v then ("..." ^ ident a.v_name)
					else ident a.v_name
				) f.tf_args
			(* Resort to `arguments` special object for ES < 6 *)
			else begin
				check_var_declaration v;
				let non_rest_args = List.rev args_rev in
				let args_decl = declare_rest_args_legacy ctx.com (List.length non_rest_args) v in
				let body =
					let el =
						match f.tf_expr.eexpr with
						| TBlock el -> args_decl @ el
						| _ -> args_decl @ [f.tf_expr]
					in
					mk (TBlock el) f.tf_expr.etype f.tf_expr.epos
				in
				{ f with tf_args = non_rest_args; tf_expr = body }, mk_non_rest_arg_names non_rest_args
			end
		| _ ->
			f, mk_non_rest_arg_names f.tf_args
	in
	spr ctx keyword;
	spr ctx "(";
	spr ctx (String.concat "," args);
	spr_token ctx ") ";
	let body = fun_block ctx f pos in
	(match emit with
	| None -> gen_expr ctx body
	| Some emit -> emit ctx f body);
	ctx.in_value <- fst old;
	ctx.in_loop <- snd old;
	ctx.separator <- true

and gen_block_element ?(newline_after=false) ?(keep_blocks=false) ctx e =
	match e.eexpr with
	| TBlock el when not keep_blocks ->
		List.iter (gen_block_element ~newline_after ctx) el
	| TCall ({ eexpr = TIdent "__feature__" }, { eexpr = TConst (TString f) } :: eif :: eelse) ->
		if has_feature ctx f then
			gen_block_element ~newline_after ctx eif
		else (match eelse with
			| [] -> ()
			| [e] -> gen_block_element ~newline_after ctx e
			| _ -> die "" __LOC__)
	| TFunction _ ->
		gen_block_element ~newline_after ctx (mk (TParenthesis e) e.etype e.epos)
	| TObjectDecl fl ->
		List.iter (fun (_,e) -> gen_block_element ~newline_after ctx e) fl
	| _ ->
		if not newline_after then newline ctx;
		gen_expr ctx e;
		if newline_after then newline ctx

and assign_value ctx e =
	let v = match ctx.in_value with None -> die "" __LOC__ | Some v -> v in
	mk (TBinop (Ast.OpAssign,mk (TLocal v) t_dynamic e.epos,e)) e.etype e.epos

and open_value ctx pos =
	ctx.open_values <- ctx.open_values + 1;
	let old_value = ctx.in_value and old_loop = ctx.in_loop in
	let r = alloc_var VGenerated "$r" t_dynamic pos in
	ctx.in_value <- Some r;
	ctx.in_loop <- false;
	spr ctx "(function($this) {";
	let b = open_block ctx in
	newline ctx;
	spr ctx "var $r";
	newline ctx;
	(fun() ->
		newline ctx;
		spr ctx "return $r";
		b();
		newline ctx;
		spr ctx "}";
		ctx.in_value <- old_value;
		ctx.in_loop <- old_loop;
		print ctx "(%s))" (this ctx)
	)

and gen_value ctx e =
	let node = e.eexpr in
	let mapping = add_mapping ctx e in
	(match node with
	| TConst c -> gen_constant ctx e.epos c
	| TLocal v -> spr ctx (ident v.v_name)
	| TArray _
	| TBinop _
	| TField _
	| TEnumParameter _
	| TEnumIndex _
	| TTypeExpr _
	| TParenthesis _
	| TObjectDecl _
	| TArrayDecl _
	| TNew _
	| TUnop _
	| TFunction _
	| TIdent _ ->
		gen_expr_body ctx e
	| TMeta (_,e1) ->
		gen_value ctx e1
	| TCall (e,el) ->
		gen_call ctx e el true
	| TReturn _
	| TBreak
	| TContinue ->
		unsupported e.epos
	| TCast (e1, None) ->
		gen_value ctx e1
	| TCast (e1, Some t) ->
		print ctx "%s.__cast(" (ctx.type_accessor (TClassDecl { null_class with cl_path = ["js"],"Boot" }));
		gen_value ctx e1;
		spr ctx " , ";
		spr ctx (ctx.type_accessor t);
		spr ctx ")"
	| TVar _
	| TFor _
	| TWhile _
	| TThrow _ ->
		(* value is discarded anyway *)
		let v = open_value ctx e.epos in
		gen_expr ctx e;
		v()
	| TBlock [e] ->
		gen_value ctx e
	| TBlock el ->
		let v = open_value ctx e.epos in
		let rec loop = function
			| [] ->
				spr ctx "return null";
			| [e] ->
				gen_expr ctx (assign_value ctx e);
			| e :: l ->
				gen_expr ctx e;
				newline ctx;
				loop l
		in
		loop el;
		v();
	| TIf (cond,e,eo) ->
		(* remove parenthesis unless it's an operation with higher precedence than ?: *)
		let cond = (match cond.eexpr with
			| TParenthesis { eexpr = TBinop ((Ast.OpAssign | Ast.OpAssignOp _),_,_) | TIf _ } -> cond
			| TParenthesis e -> e
			| _ -> cond
		) in
		gen_value ctx cond;
		spr ctx " ? ";
		gen_value ctx e;
		spr ctx " : ";
		(match eo with
		| None -> spr_token ctx "null"
		| Some e -> gen_value ctx e);
	| TSwitch (cond,cases,def) ->
		let v = open_value ctx e.epos in
		gen_expr ctx (mk (TSwitch (cond,
			List.map (fun (e1,e2) -> (e1,assign_value ctx e2)) cases,
			match def with None -> None | Some e -> Some (assign_value ctx e)
		)) e.etype e.epos);
		v()
	| TTry (b,catchs) ->
		let v = open_value ctx e.epos in
		let block e = mk (TBlock [e]) e.etype e.epos in
		gen_expr ctx (mk (TTry (block (assign_value ctx b),
			List.map (fun (v,e) -> v, block (assign_value ctx e)) catchs
		)) e.etype e.epos);
		v());
	restore_mapping ctx mapping

and gen_syntax ctx meth args pos =
	match meth, args with
	| "construct", cl :: params ->
		spr ctx "new ";
		begin
			match cl.eexpr with
			| TConst (TString cl) ->
				spr ctx cl
			| _ ->
				gen_value ctx cl
		end;
		spr ctx "(";
		concat ctx "," (gen_value ctx) params;
		spr ctx ")"
	| "instanceof", [o;t] ->
		spr ctx "((";
		gen_value ctx o;
		print ctx ") instanceof ";
		gen_value ctx t;
		spr ctx ")"
	| "typeof", [o] ->
		spr ctx "typeof(";
		gen_value ctx o;
		spr ctx ")"
	| "strictEq" , [x;y] ->
		(* add extra parenthesis here because of operator precedence *)
		spr ctx "((";
		gen_value ctx x;
		spr ctx ") === ";
		gen_value ctx y;
		spr ctx ")";
	| "strictNeq" , [x;y] ->
		(* add extra parenthesis here because of operator precedence *)
		spr ctx "((";
		gen_value ctx x;
		spr ctx ") !== ";
		gen_value ctx y;
		spr ctx ")";
	| "delete" , [o;f] ->
		spr ctx "delete(";
		gen_value ctx o;
		spr ctx "[";
		gen_value ctx f;
		spr ctx "]";
		spr ctx ")";
	| "code", code :: args ->
		let code, code_pos =
			match code.eexpr with
			| TConst (TString s) -> s, code.epos
			| _ -> abort "The `code` argument for js.Syntax.code must be a string constant" code.epos
		in
		begin
			match args with
			| [] when code = "this" ->
				spr_token ctx (this ctx)
			| _ ->
				let rec reveal_expr expr =
					match expr.eexpr with
						| TCast (e, _) | TMeta (_, e) -> reveal_expr e
						| _ -> expr
				in
				let args = List.map
					(fun arg ->
						match (reveal_expr arg).eexpr with
							| TIf _ | TBinop _ | TUnop _ -> { arg with eexpr = TParenthesis arg }
							| _ -> arg
					)
					args
				in
				Codegen.interpolate_code ctx.com code args (spr ctx) (gen_value ctx) code_pos
		end
	| "plainCode", [code] ->
		let code =
			match code.eexpr with
			| TConst (TString s) -> s
			| _ -> abort "The `code` argument for js.Syntax.plainCode must be a string constant" code.epos
		in
		spr ctx (String.concat "\n" (ExtString.String.nsplit code "\r\n"))
	| "field" , [eobj;efield] ->
		gen_value ctx eobj;
		(match Texpr.skip efield with
		| { eexpr = TConst(TString(s)) } when valid_js_ident s ->
			spr ctx ".";
			spr ctx s;
		| _ ->
			spr ctx "[";
			gen_value ctx efield;
			spr ctx "]";
		)
	| _ ->
		abort (Printf.sprintf "Unknown js.Syntax method `%s` with %d arguments" meth (List.length args)) pos

let generate_package_create ctx (p,_) =
	let rec loop acc = function
		| [] -> ()
		| p :: l when Hashtbl.mem ctx.packages (p :: acc) -> loop (p :: acc) l
		| p :: l ->
			Hashtbl.add ctx.packages (p :: acc) ();
			(match acc with
			| [] ->
				if ctx.js_modern then
					print ctx "var %s = {}" p
				else
					print ctx "var %s = %s || {}" p p
			| _ ->
				let p = String.concat "." (List.rev acc) ^ (field p) in
				if ctx.js_modern then
					print ctx "%s = {}" p
				else
					print ctx "if(!%s) %s = {}" p p
			);
			ctx.separator <- true;
			newline ctx;
			loop (p :: acc) l
	in
	match p with
	| [] -> print ctx "var "
	| _ -> loop [] p

let check_field_name c f =
	match f.cf_name with
	| "prototype" | "__proto__" | "constructor" ->
		abort ("The field name '" ^ f.cf_name ^ "'  is not allowed in JS") (match f.cf_expr with None -> c.cl_pos | Some e -> e.epos);
	| _ -> ()

(* convert a.b.c to ["a"]["b"]["c"] *)
let path_to_brackets path =
	let parts = ExtString.String.nsplit path "." in
	"[\"" ^ (String.concat "\"][\"" parts) ^ "\"]"

external prefetch_js_field : texpr array -> unit = "haxe_prefetch_js_field" [@@noalloc]

let prefetch_field cf e =
	match cf.cf_saved_expr with
	| Some saved when e == saved.se_expr && Array.length saved.se_js_hints <> 0 ->
		prefetch_js_field saved.se_js_hints
	| _ -> ()

(* Cache only the bytes of a function body. Always emit its header, so
   resolution of rest arguments and declaration checks remain live. *)
type static_kind = Module | Global | Syntax | Library | Ordinary

(* Guards are built in reverse visit order. Keep the link in the
   guard itself, so no cons cell or large array is needed per scan. *)
type body_guard =
	| EndGuards
	| Literal of string * string * body_guard
	| LocalName of tvar * string * body_guard
	| Declaration of tvar * string * body_guard
	| FieldName of tclass_field * string * bool * body_guard
	| StaticOwner of tclass * static_kind * body_guard
	| ParentClass of tclass * body_guard
	| PlainArgument of tvar * body_guard
	| CheckedCast of body_guard
	| EnumName of tenum_field * string * body_guard
	| ParameterName of tenum_field * int * string * body_guard
	| PushOwner of tclass * bool * body_guard
	| NewExpr of tclass * bool * bool * body_guard

type body_source = {
	name : string;
	spelling : string;
	index : int;
	lines : Lexer.lexer_file;
	revision : unit ref;
	count : int;
	before : int;
	first : int;
	mutable after : int;
	mutable final : int;
}

type cursor = {
	last : sourcemap_pos;
	col : int;
	start : int;
	comma : bool;
	source_key : (string * (int * Lexer.lexer_file)) option;
}

type saved_output +=
	| AlwaysEmit
	| SavedBody of {
		tabs : string;
		arrays : bool;
		current : sourcemap_pos;
		initial : cursor;
		files : body_source list;
		checks : body_guard;
		accesses : (module_type * string) list;
		features : string list;
		code : string;
		mappings : string;
		pending : int;
		capacity : int;
		remaining : int;
		last : cursor;
	}

let cursor smap = {
	last = smap.source_last_pos;
	col = smap.output_current_col;
	start = smap.output_last_col;
	comma = smap.print_comma;
	source_key = smap.last_source;
}

let same_position p q =
	p.source == q.source && p.file = q.file && p.line = q.line && p.col = q.col &&
	(p == unmapped) = (q == unmapped)

let same_cursor smap pos =
	same_position smap.source_last_pos pos.last &&
	smap.output_current_col = pos.col && smap.output_last_col = pos.start && smap.print_comma = pos.comma &&
	match smap.last_source,pos.source_key with
	| None,None -> true
	| Some (n,(i,l)),Some (n',(i',l')) -> n == n' && i = i' && l == l'
	| _ -> false

let self_call c = match c.cl_constructor with
	| Some f -> Meta.has Meta.SelfCall f.cf_meta
	| None -> false

let static_kind c = match c.cl_kind,c.cl_path with
	| KModuleFields _,_ -> Module
	| _,([], "") -> Global
	| _,(["js"],"Syntax") -> Syntax
	| _,(["js"],"Lib") -> Library
	| _ -> Ordinary

let array_path c = c.cl_path = ([], "Array")

(* Object-style enum access prints a parameter name from the current
   constructor signature. Array-style access uses only the index. *)
let parameter_name f i =
	match f.ef_type with
	| TFun(args,_) when i >= 0 ->
		(match List.nth_opt args i with
		| Some (name,_,_) -> name
		| None -> raise_notrace Exit)
	| _ -> raise_notrace Exit

(* Only the final argument with no default can trigger a rest-argument
   rewrite. Only parameterless aliases need no substitution;
   never force a type while validating a saved body. *)
let plain_argument v =
	let rec ready depth t = match t with
		| TMono {tm_type = Some t} | TLazy {contents = LAvailable t}
		| TType({t_params = []; t_type = t},[])
		| TAbstract({a_path = [],"Null"},[t]) -> depth > 0 && ready (depth - 1) t
		| TLazy _ | TType _ -> false
		| _ -> not (ExtType.is_rest t)
	in
	ready 8 v.v_type

(* A checked cast creates a fresh copy of null_class with a fixed
   js.Boot path. Only reuse the recorded accessor input while the live
   template still selects the ordinary, non-extern path. The destination
   type itself is checked by the ordered accessor replay. *)
let plain_boot () =
	null_class.cl_kind = KNormal && not (has_class_flag null_class CExtern)

let rec valid_guard ctx = function
	| CheckedCast rest -> plain_boot () && valid_guard ctx rest
	| EndGuards -> true
	| PlainArgument(v,rest) -> plain_argument v && valid_guard ctx rest
	| Literal(s,n,rest) -> String.equal s n && valid_guard ctx rest
	| LocalName(v,n,rest) -> String.equal v.v_name n && valid_guard ctx rest
	(* A Node.js request can reserve additional names between generations. *)
	| Declaration(v,n,rest) -> String.equal v.v_name n && not (needs_rename n) && valid_guard ctx rest
	| FieldName(f,n,self,rest) ->
		String.equal f.cf_name n && Meta.has Meta.SelfCall f.cf_meta = self && valid_guard ctx rest
	| StaticOwner(c,kind,rest) -> static_kind c = kind && valid_guard ctx rest
	| ParentClass(c,rest) ->
		(match ctx.current.cl_super with Some (p,_) -> p == c | None -> false) && valid_guard ctx rest
	| EnumName(f,n,rest) -> String.equal f.ef_name n && valid_guard ctx rest
	| ParameterName(f,i,n,rest) ->
		(match parameter_name f i with
		| name -> String.equal name n
		| exception Exit -> false) && valid_guard ctx rest
	| PushOwner(c,arr,rest) -> array_path c = arr && valid_guard ctx rest
	| NewExpr(c,arr,self,rest) -> array_path c = arr && self_call c = self && valid_guard ctx rest

(* A type spelling depends on live metadata, flattening and the path cache.
   Repeat the actual accessor calls in order. A failed check must leave the
   ordinary generator with its original cache, even on a slot collision. *)
let valid_accesses ctx = function
	| [] -> true
	| accesses ->
		let paths = Array.copy ctx.paths in
		match List.for_all (fun (t,n) -> String.equal (ctx.type_accessor t) n) accesses with
		| true -> true
		| false | exception Invalid_argument _ ->
			Array.blit paths 0 ctx.paths 0 (Array.length paths);
			false
		| exception exn ->
			Array.blit paths 0 ctx.paths 0 (Array.length paths);
			raise exn

let valid_source smap s =
	String.equal s.name s.spelling &&
	match Hashtbl.find smap.sources_hash s.name with
	| i,l ->
		i = s.index && l == s.lines && Lexer.same_lines l s.revision && l.lcount = s.count &&
		l.lsorted && l.lmaxline = l.lline && l.lcached = s.count && l.llast = s.before && l.llastindex = s.first
	| exception Not_found -> false

(* Strings can alias bytes held by a macro resource. A pointer to the
   original literal or name is not a snapshot of its contents. *)
let copy_string s = Bytes.unsafe_to_string (Bytes.of_string s)

(* This table belongs to a single generation. Only publish private
   copies, never the input, even on a collision. Large literals bypass
   the table so that abandoned guards cannot pin large buffers. *)
let snapshot ctx s =
	if String.length s > 256 then copy_string s else
	let table = ctx.snapshots in
	let i = Hashtbl.hash s land (Array.length table - 1) in
	let saved = table.(i) in
	if String.equal s saved then saved else begin
		let saved = copy_string s in
		table.(i) <- saved;
		saved
	end

let guards ctx smap arrays body =
	let guards = ref EndGuards and files = ref [] in
	(* During this read-only walk, the same object cannot change between
	   two reads. Index already emitted guards, not mutable names or IDs.
	   A collision only adds a redundant check. A local read by itself
	   does not cover the reserved-name test at a later declaration. *)
	let recent = Array.make 32 EndGuards in
	let remember i item =
		guards := item;
		recent.(i) <- item
	in
	let require b = if not b then raise_notrace Exit in
	let budget = ref 262144 and nodes = ref 32768 in
	let save s =
		budget := !budget - String.length s;
		require (!budget >= 0);
		snapshot ctx s
	in
	let rec known name = function
		| [] -> false
		| s :: rest -> s.name == name || known name rest
	in
	let source name =
		if not (known name !files) then begin
			require (List.length !files < 16);
			let index,l = try Hashtbl.find smap.sources_hash name with Not_found -> raise_notrace Exit in
			require (l.Lexer.lline = l.lmaxline && l.lcached = l.lcount && l.lsorted);
			files := {name;spelling = save name;index;lines = l;revision = Lexer.watch_lines l;count = l.lcount;
				before = l.llast;first = l.llastindex;after = 0;final = 0} :: !files
		end
	in
	let local v declare =
		let i = v.v_id land 31 in
		match recent.(i) with
		| Declaration(w,_,_) when v == w -> ()
		| LocalName(w,_,_) when not declare && v == w -> ()
		| _ ->
			let name = save v.v_name in
			if declare then begin
				require (not (needs_rename v.v_name));
				remember i (Declaration(v,name,!guards))
			end else
				remember i (LocalName(v,name,!guards))
	in
	let field f =
		let i = f.cf_pos.pmin land 31 in
		match recent.(i) with
		| FieldName(g,_,_,_) when f == g -> ()
		| _ -> remember i (FieldName(f,save f.cf_name,Meta.has Meta.SelfCall f.cf_meta,!guards))
	in
	let literal s = guards := Literal(s,save s,!guards) in
	(* Walk the actual body, independently of how long its prefetch prefix
	   is. Reject constructs that can query features, force types, allocate
	   variables, warn or depend on additional generator state. *)
	let rec visit e =
		decr nodes;
		require (!nodes >= 0);
		if e.epos.pmin >= 0 then source e.epos.pfile;
		(match e.eexpr with
		| TFunction fn ->
			let rec arguments = function
				| [] -> ()
				| (v,default) :: rest ->
					decr nodes;
					require (!nodes >= 0);
					local v true;
					(match default with
					| None when rest = [] ->
						require (plain_argument v);
						guards := PlainArgument(v,!guards)
					| None | Some {eexpr = TConst TNull} -> ()
					(* Default expressions are outside Type.iter. The generated
					   comparison and assignment refer to this parameter. *)
					| Some value -> visit value);
					arguments rest
			in
			arguments fn.tf_args
		| TConst TSuper ->
			(* Accessor checks cover the spelling of this specific parent. *)
			(match ctx.current.cl_super with
			| Some (c,_) -> guards := ParentClass(c,!guards)
			| None -> raise_notrace Exit)
		| TIdent s ->
			(* __define_feature__ only emits its second argument. Other
			   intrinsics can query features, warn, or read resources. *)
			require (String.length s = 0 || (s.[0] <> '_' && s.[0] <> '`') || s = "__define_feature__");
			literal s
		| TCast(_,Some _) ->
			require (plain_boot ());
			guards := CheckedCast !guards
		| TFor _ | TMeta((Meta.LoopLabel,_,_),_) ->
			raise_notrace Exit
		| TEnumParameter(_,f,i) ->
			if not arrays then guards := ParameterName(f,i,save (parameter_name f i),!guards)
		| TLocal v -> local v false
		| TConst (TString s | TFloat s) -> literal s
		| TObjectDecl fl -> List.iter (fun ((name,_,_),_) -> literal name) fl
		| TVar(v,_) -> local v true
		| TTry(_,catches) -> List.iter (fun (v,_) -> local v true) catches
		| TField(_,fa) ->
			require (not (is_iterator_field_access fa));
			(match fa with
			| FDynamic s -> literal s
			| FEnum(_,f) -> guards := EnumName(f,save f.ef_name,!guards)
			| FInstance(_,_,f) | FAnon f -> field f
			| FStatic(c,f) ->
				let kind = static_kind c in
				(* Interpolation can report errors. Module fields and exception
				   helpers read additional metadata or the current catch stack. *)
				require (match kind,f.cf_name with
					| Module,_ | Syntax,"code" | Library,("rethrow" | "getOriginalException")
					| _,("name" | "length") -> false
					| _ -> true);
				let i = c.cl_pos.pmin land 31 in
				(match recent.(i) with
				| StaticOwner(d,_,_) when c == d -> ()
				| _ -> remember i (StaticOwner(c,kind,!guards)));
				field f
			| FClosure(owner,f) ->
				field f;
				(match owner with
				| Some (c,_) when f.cf_name = "push" -> guards := PushOwner(c,array_path c,!guards)
				| _ -> ()))
		| TNew(c,_,_) ->
			let i = c.cl_pos.pmin land 31 in
			(match recent.(i) with
			| NewExpr(d,_,_,_) when c == d -> ()
			| _ -> remember i (NewExpr(c,array_path c,self_call c,!guards)))
		| TTypeExpr _ | TConst _ | TArray _ | TBinop _ | TParenthesis _ | TArrayDecl _ | TCall _
		| TUnop _ | TBlock _ | TIf _ | TWhile _ | TSwitch _ | TReturn _ | TBreak | TContinue
		| TThrow _ | TCast(_,None) | TMeta _ | TEnumIndex _ -> ());
		iter visit e
	in
	try
		(match smap.last_source with
		| None -> ()
		| Some (name,(i,l)) ->
			source name;
			let s = List.hd !files in
			require (s.index = i && s.lines == l));
		visit body;
		Some (!files,!guards,!budget)
	with Exit | Stack_overflow -> None

let capture_source s =
	s.after <- s.lines.Lexer.llast;
	s.final <- s.lines.Lexer.llastindex

let replay_source s =
	s.lines.Lexer.llast <- s.after;
	s.lines.Lexer.llastindex <- s.final

let appended buf n = Rbuffer.sub buf n (Rbuffer.length buf - n)

let mapping_length smap = Rbuffer.length smap.mappings + smap.mapping_pos

let appended_mappings smap start =
	let split = Rbuffer.length smap.mappings in
	if start < split then
		appended smap.mappings start ^ Bytes.sub_string smap.mapping_buf 0 smap.mapping_pos
	else
		Bytes.sub_string smap.mapping_buf (start - split) (smap.mapping_pos - (start - split))

(* A shifted window is safe when all segments fit with the encoder's
   full reserve. Otherwise require the exact original buffer boundary. *)
let fits smap n = smap.mapping_pos + n <= Bytes.length smap.mapping_buf - 53

let replay_mappings smap text remaining =
	let n = String.length text in
	if fits smap n || smap.mapping_pos + n = remaining then begin
		Bytes.blit_string text 0 smap.mapping_buf smap.mapping_pos n;
		smap.mapping_pos <- smap.mapping_pos + n
	end else begin
		flush_mappings smap;
		Rbuffer.add_substring smap.mappings text 0 (n - remaining);
		Bytes.blit_string text (n - remaining) smap.mapping_buf 0 remaining;
		smap.mapping_pos <- remaining
	end

(* Record writes, not syntax: a closure in a null comparison is not
   bound, while an Array.push closure enables two helpers in order.
   The guard walk excludes all feature queries and user callbacks. *)
let record_features ctx f =
	let old = ctx.recording in
	ctx.recording <- Some [];
	match f () with
	| () ->
		let names = ctx.recording in
		ctx.recording <- old;
		(match names with Some l -> List.rev l | None -> assert false)
	| exception exn ->
		ctx.recording <- old;
		raise exn

let emit_body saved smap ctx e =
	let hints = saved.se_js_hints in
	let ordinary () = prefetch_js_field hints; gen_expr ctx e in
	let enum = Common.defined ctx.com Define.JsEnumsAsArrays in
	match saved.se_generated with
	| Some (SavedBody {tabs;arrays;current;initial;files;checks;accesses;features;code;mappings;pending;capacity;remaining;last})
		when !modern_keywords && tabs = ctx.tabs && arrays = enum && same_position current smap.current_expr &&
			(fits smap (String.length mappings) || pending = smap.mapping_pos && capacity = Bytes.length smap.mapping_buf) &&
			same_cursor smap initial && List.for_all (valid_source smap) files &&
			valid_guard ctx checks && valid_accesses ctx accesses ->
		List.iter (add_feature ctx) features;
		Rbuffer.add_string ctx.buf code;
		replay_mappings smap mappings remaining;
		ctx.separator <- false;
		smap.output_current_col <- last.col;
		smap.output_last_col <- last.start;
		smap.source_last_pos <- last.last;
		smap.print_comma <- last.comma;
		smap.last_source <- last.source_key;
		List.iter replay_source files
	| Some _ -> ordinary ()
	| None when not !modern_keywords -> ordinary ()
	| None ->
		prefetch_js_field hints;
		if Array.length ctx.snapshots = 0 then ctx.snapshots <- Array.make 1024 "";
		match guards ctx smap enum e with
		| None -> saved.se_generated <- Some AlwaysEmit; gen_expr ctx e
		| Some (files,checks,limit) ->
			let values = ctx.open_values and initial = cursor smap in
			let n = Rbuffer.length ctx.buf and m = mapping_length smap in
			let current = smap.current_expr and pending = smap.mapping_pos in
			let accessor = ctx.type_accessor and accesses = ref [] and budget = ref limit in
			ctx.type_accessor <- (fun t ->
				let s = accessor t in
				if !budget >= 0 then begin
					budget := !budget - String.length s;
					if !budget >= 0 then accesses := (t,snapshot ctx s) :: !accesses
				end;
				s
			);
			let features =
				match record_features ctx (fun () -> gen_expr ctx e) with
				| names -> ctx.type_accessor <- accessor; names
				| exception exn -> ctx.type_accessor <- accessor; raise exn
			in
			if ctx.open_values <> values || ctx.separator || !budget < 0 ||
				Rbuffer.length ctx.buf - n > 262144 || mapping_length smap - m > 262144 then
				saved.se_generated <- Some AlwaysEmit
			else begin
				List.iter capture_source files;
				let code = appended ctx.buf n and mappings = appended_mappings smap m in
				saved.se_generated <- Some (SavedBody {
					tabs = snapshot ctx ctx.tabs; arrays = enum; current; initial; files; checks;
					accesses = List.rev !accesses; features; code; mappings; pending; capacity = Bytes.length smap.mapping_buf;
					remaining = smap.mapping_pos; last = cursor smap
				})
			end

let gen_field_expr gen ctx c cf e =
	match cf.cf_saved_expr,e.eexpr,ctx.smap with
	| Some saved,TFunction fn,Some smap when e == saved.se_expr && ctx.es_version = 5 &&
			Array.length saved.se_js_hints >= 16 &&
			c.cl_module.m_extra.m_processed <> 0 && c.cl_module.m_extra.m_processed < ctx.com.compilation_step ->
		let mapping = add_mapping ctx e in
		let emit ctx f body =
			(* fun_block can prepend defaults from the original argument list.
			   A rest rewrite instead replaces f and synthesizes identifiers. *)
			if f == fn then emit_body saved smap ctx body
			else (prefetch_field cf e; gen_expr ctx body)
		in
		gen_function ~emit ctx fn e.epos;
		restore_mapping ctx mapping
	| _ -> prefetch_field cf e; gen ctx e

let gen_module_fields ctx m c fl =
	List.iter (fun f ->
		let name = module_field m f in
		match f.cf_expr with
		| None when not (is_physical_field f) ->
			()
		| None ->
			print ctx "var %s = null" name;
			newline ctx
		| Some e ->
			match e.eexpr with
			| TFunction fn ->
				ctx.id_counter <- 0;
				print ctx "function %s" name;
				prefetch_field f e;
				gen_function ~keyword:"" ctx fn e.epos;
				ctx.separator <- false;
				newline ctx;
				process_expose f.cf_meta (fun () -> module_field_expose_path m.m_path f) (fun s ->
					print ctx "$hx_exports%s = %s" (path_to_brackets s) name;
					newline ctx
				)
			| _ ->
				ctx.statics <- (c,f,e) :: ctx.statics
	) fl

let gen_class_static_field ctx c cl_path f =
	match f.cf_expr with
	| None | Some { eexpr = TConst TNull } when not (has_feature ctx "Type.getClassFields") ->
		()
	| None when not (is_physical_field f) ->
		()
	| None ->
		print ctx "%s%s = null" (s_path ctx cl_path) (static_field ctx c f);
		newline ctx
	| Some e ->
		match e.eexpr with
		| TFunction _ ->
			let path = (s_path ctx cl_path) ^ (static_field ctx c f) in
			ctx.id_counter <- 0;
			print ctx "%s = " path;
			process_expose f.cf_meta (fun () -> (dot_path cl_path) ^ "." ^ f.cf_name) (fun s -> print ctx "$hx_exports%s = " (path_to_brackets s));
			gen_field_expr gen_value ctx c f e;
			newline ctx;
		| _ ->
			ctx.statics <- (c,f,e) :: ctx.statics

let can_gen_class_field ctx = function
	| { cf_expr = (None | Some { eexpr = TConst TNull }) } when not (has_feature ctx "Type.getInstanceFields") ->
		false
	| f when has_class_field_flag f CfExtern ->
		false
	| f ->
		is_physical_field f

let gen_class_field ctx c f =
	ctx.deprecation_context <- {ctx.deprecation_context with field_meta = f.cf_meta};
	check_field_name c f;
	match f.cf_expr with
	| None ->
		newprop ctx;
		print ctx "%s: " (anon_field f.cf_name);
		print ctx "null";
	| Some e ->
		newprop ctx;
		print ctx "%s: " (anon_field f.cf_name);
		ctx.id_counter <- 0;
		gen_field_expr gen_value ctx c f e;
		ctx.separator <- false

let generate_class___name__ ctx cl_path =
	if has_feature ctx "js.Boot.isClass" then begin
		let p = s_path ctx cl_path in
		print ctx "%s.__name__ = " p;
		(match has_feature ctx "Type.getClassName", cl_path with
			| true, _
			| _, ([], ("Array" | "String")) ->
				print ctx "\"%s\"" (dot_path cl_path)
			| _ ->
				print ctx "true"
		);
		newline ctx;
	end

let generate_class___isInterface__ ctx c =
	if (has_class_flag c CInterface) && has_feature ctx "js.Boot.isInterface" then begin
		let p = s_path ctx c.cl_path in
		print ctx "%s.__isInterface__ = true" p;
		newline ctx;
	end

let get_generated_class_path = function
	(* we want to generate abstract implementations with the path of the abstract itself, unless there is @:native involved *)
	| { cl_kind = KAbstractImpl a; cl_meta = m } when not (Meta.has Meta.Native m) ->
		a.a_path
	| { cl_path = p } ->
		p

let is_abstract_impl c = match c.cl_kind with KAbstractImpl _ -> true | _ -> false

let generate_class_es3 ctx c =
	let cl_path = get_generated_class_path c in
	let is_abstract_impl = is_abstract_impl c in

	if ctx.js_flatten then
		print ctx "var "
	else
		generate_package_create ctx cl_path;

	let p = s_path ctx cl_path in
	let dotp = dot_path cl_path in
	let added_to_hxClasses = ctx.has_resolveClass && not is_abstract_impl in

	(* Do not add to $hxClasses on same line as declaration to make sure not to trip js debugger *)
	(* when it tries to get a string representation of a class. Will be added below *)
	if ctx.com.debug || ctx.js_modern || not added_to_hxClasses then
		print ctx "%s = " p
	else
		print ctx "%s = $hxClasses[\"%s\"] = " p dotp;

	if not ctx.com.debug then
		process_expose c.cl_meta (fun () -> dotp) (fun s -> print ctx "$hx_exports%s = " (path_to_brackets s));

	if is_abstract_impl then begin
		(* abstract implementations only contain static members and don't need to have constructor functions *)
		print ctx "{}";
		ctx.separator <- true
	end else begin
		match c.cl_constructor with
		| Some ({ cf_expr = Some e } as cf) ->
			gen_field_expr gen_expr ctx c cf e
		| _ -> (print ctx "function() { }"); ctx.separator <- true
	end;

	newline ctx;

	if (ctx.js_modern || ctx.com.debug) && added_to_hxClasses then begin
		print ctx "$hxClasses[\"%s\"] = %s" dotp p;
		newline ctx;
	end;

	if ctx.com.debug then
		process_expose c.cl_meta (fun () -> dotp) (fun s -> begin
			print ctx "$hx_exports%s = %s" (path_to_brackets s) p;
			newline ctx;
		end);

	if not is_abstract_impl then begin
		generate_class___name__ ctx cl_path;
		generate_class___isInterface__ ctx c;
	end;

	if ctx.has_interface_check then
		(match c.cl_implements with
		| [] -> ()
		| l ->
			print ctx "%s.__interfaces__ = [%s]" p (String.concat "," (List.map (fun (i,_) -> ctx.type_accessor (TClassDecl i)) l));
			newline ctx;
		);

	let gen_props props =
		String.concat "," (List.map (fun (p,v) -> p ^":\""^v^"\"") props) in
	let has_property_reflection =
		(has_feature ctx "Reflect.getProperty") || (has_feature ctx "Reflect.setProperty") in

	if has_property_reflection then begin
		(match Codegen.get_properties c.cl_ordered_statics with
		| [] -> ()
		| props ->
			print ctx "%s.__properties__ = {%s}" p (gen_props props);
			ctx.separator <- true;
			newline ctx);
	end;

	List.iter (gen_class_static_field ctx c cl_path) c.cl_ordered_statics;

	let has_class = has_feature ctx "js.Boot.getClass" && (c.cl_super <> None || c.cl_ordered_fields <> [] || c.cl_constructor <> None) in
	let has_prototype = c.cl_super <> None || has_class || List.exists (can_gen_class_field ctx) c.cl_ordered_fields in
	if has_prototype then begin
		(match c.cl_super with
		| None -> print ctx "%s.prototype = {" p;
		| Some (csup,_) ->
			let psup = ctx.type_accessor (TClassDecl csup) in
			print ctx "%s.__super__ = %s" p psup;
			newline ctx;
			print ctx "%s.prototype = $extend(%s.prototype,{" p psup;
		);

		let bend = open_block ctx in
		List.iter (fun f -> if can_gen_class_field ctx f then gen_class_field ctx c f) c.cl_ordered_fields;
		if has_class then begin
			newprop ctx;
			print ctx "__class__: %s" p;
		end;

		if has_property_reflection then begin
			let props = Codegen.get_properties c.cl_ordered_fields in
			(match c.cl_super with
			| _ when props = [] -> ()
			| Some (csup,_) when Codegen.has_properties csup ->
				newprop ctx;
				let psup = ctx.type_accessor (TClassDecl csup) in
				print ctx "__properties__: $extend(%s.prototype.__properties__,{%s})" psup (gen_props props)
			| _ ->
				newprop ctx;
				print ctx "__properties__: {%s}" (gen_props props));
		end;

		bend();
		print ctx "\n}";
		(match c.cl_super with None -> ctx.separator <- true | _ -> print ctx ")");
		newline ctx
	end;
	flush ctx

let generate_class_es6 ctx c =
	let cl_path = get_generated_class_path c in
	let p = s_path ctx cl_path in
	let dotp = dot_path cl_path in

	let cls_name =
		if not ctx.js_flatten && (fst cl_path) <> [] then begin
			generate_package_create ctx cl_path;
			print ctx "%s = " p;
			Path.flat_path cl_path
		end else
			p
	in
	print ctx "class %s" cls_name;

	Option.may (fun (csup,_) ->
		let psup = ctx.type_accessor (TClassDecl csup) in
		print ctx " extends %s" psup
	) c.cl_super;

	spr ctx " {";
	let close_block = open_block ctx in

	(match c.cl_constructor with
	| Some ({ cf_expr = Some ({ eexpr = TFunction f; epos = p } as e) } as cf) ->
		newline ctx;
		prefetch_field cf e;
		gen_function ~keyword:"constructor" ctx f p;
		ctx.separator <- false
	| _ -> ());

	let method_def_name cf =
		if valid_js_ident cf.cf_name then cf.cf_name else "\"" ^ cf.cf_name ^ "\""
	in

	let nonmethod_fields =
		List.filter (fun cf ->
			match cf.cf_kind, cf.cf_expr with
			| Method _, Some ({ eexpr = TFunction f; epos = pos } as e) ->
				check_field_name c cf;
				newline ctx;
				prefetch_field cf e;
				gen_function ~keyword:(method_def_name cf) ctx f pos;
				ctx.separator <- false;
				false
			| _ ->
				true
		) c.cl_ordered_fields
	in

	let exposed_static_methods = ref [] in
	let nonmethod_statics =
		List.filter (fun cf ->
			match cf.cf_kind, cf.cf_expr with
			| Method _, Some ({ eexpr = TFunction f; epos = pos } as e) ->
				check_field_name c cf;
				newline ctx;
				prefetch_field cf e;
				gen_function ~keyword:("static " ^ (method_def_name cf)) ctx f pos;
				ctx.separator <- false;

				process_expose cf.cf_meta (fun () -> dotp  ^ "." ^ cf.cf_name) (fun s -> exposed_static_methods := (s,cf.cf_name) :: !exposed_static_methods);

				false
			| _ -> true
		) c.cl_ordered_statics
	in

	close_block ();
	newline ctx;
	spr ctx "}";
	newline ctx;

	List.iter (fun (path,name) ->
		print ctx "$hx_exports%s = %s.%s;" (path_to_brackets path) p name;
		newline ctx
	) !exposed_static_methods;

	List.iter (gen_class_static_field ctx c cl_path) nonmethod_statics;

	let is_abstract_impl = is_abstract_impl c in

	begin
		let added = ref false in
		if ctx.has_resolveClass && not is_abstract_impl then begin
			added := true;
			print ctx "$hxClasses[\"%s\"] = " dotp
		end;
		process_expose c.cl_meta (fun () -> dotp) (fun s -> added := true; print ctx "$hx_exports%s = " (path_to_brackets s));
		if !added then begin
			spr ctx p;
			newline ctx;
		end;
	end;

	if not is_abstract_impl then begin
		generate_class___name__ ctx cl_path;
		generate_class___isInterface__ ctx c;
	end;

	if ctx.has_interface_check then
		(match c.cl_implements with
		| [] -> ()
		| l ->
			print ctx "%s.__interfaces__ = [%s]" p (String.concat "," (List.map (fun (i,_) -> ctx.type_accessor (TClassDecl i)) l));
			newline ctx;
		);

	let has_property_reflection =
		(has_feature ctx "Reflect.getProperty") || (has_feature ctx "Reflect.setProperty")
	in
	let gen_props props =
		String.concat "," (List.map (fun (p,v) -> p ^": \""^v^"\"") props)
	in

	if has_property_reflection then begin
		(match Codegen.get_properties nonmethod_statics with
		| [] -> ()
		| props ->
			print ctx "%s.__properties__ = {%s}" p (gen_props props);
			ctx.separator <- true;
			newline ctx);
	end;

	(match c.cl_super with
	| Some (csup,_) ->
		if ctx.has_interface_check || has_feature ctx "Type.getSuperClass" then begin
			let psup = ctx.type_accessor (TClassDecl csup) in
			print ctx "%s.__super__ = %s" p psup;
			newline ctx
		end
	| None -> ());

	let has_class = has_feature ctx "js.Boot.getClass" && (c.cl_super <> None || c.cl_ordered_fields <> [] || c.cl_constructor <> None) in
	let props_to_generate = if has_property_reflection then Codegen.get_properties c.cl_ordered_fields else [] in
	let fields_to_generate =
		if has_feature ctx "Type.getInstanceFields" then
			if (has_class_flag c CInterface) then
				List.filter is_physical_field c.cl_ordered_fields
			else
				List.filter is_physical_var_field nonmethod_fields
		else
			[]
	in

	if has_class || props_to_generate <> [] || fields_to_generate <> [] then begin
		print ctx "Object.assign(%s.prototype, {" p;
		let bend = open_block ctx in

		if has_class then begin
			newprop ctx;
			print ctx "__class__: %s" p
		end;

		if fields_to_generate <> [] then begin
			List.iter (gen_class_field ctx c) fields_to_generate;
		end;

		if props_to_generate <> [] then begin
			newprop ctx;
			match c.cl_super with
			| Some (csup, _) when Codegen.has_properties csup ->
				let psup = ctx.type_accessor (TClassDecl csup) in
				print ctx "__properties__: Object.assign({}, %s.prototype.__properties__, {%s})" psup (gen_props props_to_generate)
			| _ ->
				print ctx "__properties__: {%s}" (gen_props props_to_generate)
		end;

		bend();
		print ctx "\n})";
		newline ctx
	end;

	flush ctx

let generate_class ctx c =
	ctx.current <- c;
	ctx.deprecation_context <- {ctx.deprecation_context with class_meta = c.cl_meta};
	ctx.id_counter <- 0;
	(match c.cl_path with
	| [],"Function" -> abort "This class redefine a native one" c.cl_pos
	| _ -> ());
	match c.cl_kind with
	| KModuleFields m ->
		gen_module_fields ctx m c c.cl_ordered_statics
	| _ ->
		if ctx.es_version >= 6 then
			generate_class_es6 ctx c
		else
			generate_class_es3 ctx c

let generate_enum ctx e =
	let p = s_path ctx e.e_path in
	let dotp = dot_path e.e_path in
	let has_enum_feature = has_feature ctx "has_enum" in
	if ctx.js_flatten then
		print ctx "var "
	else
		generate_package_create ctx e.e_path;
	print ctx "%s = " p;
	let as_objects = not (Common.defined ctx.com Define.JsEnumsAsArrays) in
	(if as_objects then
		print ctx "$hxEnums[\"%s\"] = " dotp
	else if has_feature ctx "Type.resolveEnum" then
		print ctx "$hxClasses[\"%s\"] = " dotp);
	spr ctx "{";
	if has_feature ctx "js.Boot.isEnum" then print ctx " __ename__:%s," (if has_feature ctx "Type.getEnumName" then "\"" ^ dotp ^ "\"" else "true");
	if as_objects then
		print ctx "__constructs__:null"
	else
		print ctx "__constructs__:[%s]" (String.concat "," (List.map (fun s -> Printf.sprintf "\"%s\"" s) e.e_names));
	let bend =
		if not as_objects then begin
			spr ctx " }";
			ctx.separator <- true;
			newline ctx;
			fun () -> ()
		end else begin
			open_block ctx
		end;
	in
	List.iter (fun n ->
		let f = PMap.find n e.e_constrs in
		if as_objects then begin
			newprop ctx;
			print ctx "%s: " (anon_field f.ef_name)
		end else
			print ctx "%s%s = " p (field f.ef_name);
		(match f.ef_type with
		| TFun (args,_) ->
			let sargs = String.concat "," (List.map (fun (n,_,_) -> ident n) args) in begin
			if as_objects then begin
				let sfields = String.concat "," (List.map (fun (n,_,_) -> (ident n) ^ ":" ^ (ident n) ) args) in
				let sparams = String.concat "," (List.map (fun (n,_,_) -> "\"" ^ (ident n) ^ "\"" ) args) in
				print ctx "($_=function(%s) { return {_hx_index:%d,%s,__enum__:\"%s\"" sargs f.ef_index sfields dotp;
				if has_enum_feature then
					spr ctx ",toString:$estr";
				print ctx "}; },$_._hx_name=\"%s\",$_.__params__ = [%s],$_)" f.ef_name sparams
			end else begin
				print ctx "function(%s) { var $x = [\"%s\",%d,%s]; $x.__enum__ = %s;" sargs f.ef_name f.ef_index sargs p;
				if has_enum_feature then
					spr ctx " $x.toString = $estr;";
				spr ctx " return $x; }";
			end end;
		| _ ->
			if as_objects then
				print ctx "{_hx_name:\"%s\",_hx_index:%d,__enum__:\"%s\"%s}" f.ef_name f.ef_index dotp (if has_enum_feature then ",toString:$estr" else "")
			else begin
				print ctx "[\"%s\",%d]" f.ef_name f.ef_index;
				newline ctx;
				if has_feature ctx "has_enum" then begin
					print ctx "%s%s.toString = $estr" p (field f.ef_name);
					newline ctx;
				end;
				print ctx "%s%s.__enum__ = %s" p (field f.ef_name) p;
			end
		);
		if not as_objects then
			newline ctx
	) e.e_names;
	bend();
	if as_objects then begin
		spr ctx "\n}";
		ctx.separator <- true;
		newline ctx;
		print ctx "%s.__constructs__ = [%s]" p (String.concat "," (List.map (fun s -> Printf.sprintf "%s%s" p (field s)) e.e_names));
		newline ctx;
	end;
	if has_feature ctx "Type.allEnums" then begin
		let ctors_without_args = List.filter (fun s ->
			let ef = PMap.find s e.e_constrs in
			match follow ef.ef_type with
				| TFun _ -> false
				| _ -> true
		) e.e_names in
		print ctx "%s.__empty_constructs__ = [%s]" p (String.concat "," (List.map (fun s -> Printf.sprintf "%s.%s" p s) ctors_without_args));
		newline ctx
	end;
	begin match Texpr.build_metadata ctx.com.basic (TEnumDecl e) with
	| None -> ()
	| Some e ->
		print ctx "%s.__meta__ = " p;
		gen_expr ctx e;
		newline ctx
	end;
	flush ctx

let generate_static ctx (c,f,e) =
	begin
	match c.cl_kind with
	| KModuleFields m ->
		print ctx "var %s = " (module_field m f);
		process_expose f.cf_meta (fun () -> module_field_expose_path m.m_path f) (fun s -> print ctx "$hx_exports%s = " (path_to_brackets s));
	| _ ->
		let cl_path = get_generated_class_path c in
		process_expose f.cf_meta (fun () -> (dot_path cl_path) ^ "." ^ f.cf_name) (fun s -> print ctx "$hx_exports%s = " (path_to_brackets s));
		print ctx "%s%s = " (s_path ctx cl_path) (static_field ctx c f);
	end;
	prefetch_field f e;
	gen_value ctx e;
	newline ctx

let generate_require ctx path meta =
	let _, args, mp = Meta.get Meta.JsRequire meta in
	let p = (s_path ctx path) in

	if ctx.js_flatten then
		spr ctx "var "
	else
		generate_package_create ctx path;

	(match args with
	| [(EConst(String(module_name,_)),_)] ->
		print ctx "%s = require(\"%s\")" p module_name
	| [(EConst(String(module_name,_)),_) ; (EConst(String(object_path,_)),_)] ->
		print ctx "%s = require(\"%s\").%s" p module_name object_path
	| _ ->
		abort "Unsupported @:jsRequire format" mp);

	newline ctx

let need_to_generate_interface ctx cl_iface =
	ctx.has_resolveClass (* generate so we can resolve it for whatever reason *)
	|| ctx.has_interface_check (* generate because we need __interfaces__ for run-time type checks *)
	|| is_directly_used ctx.com cl_iface.cl_meta (* generate because it's just directly accessed in code *)

let generate_type ctx = function
	| TClassDecl c ->
		(match c.cl_init with
		| None -> ()
		| Some e ->
			ctx.inits <- e :: ctx.inits);
		(* Special case, want to add Math.__name__ only when required, handle here since Math is extern *)
		let p = s_path ctx c.cl_path in
		if p = "Math" then generate_class___name__ ctx c.cl_path;
		(* Another special case for Std because we do not want to generate it if it's empty. *)
		if p = "Std" && c.cl_ordered_statics = [] then
			()
		else if not (has_class_flag c CExtern) then begin
			if (not (has_class_flag c CInterface)) || (need_to_generate_interface ctx c) then
				generate_class ctx c
		end else if Meta.has Meta.JsRequire c.cl_meta && is_directly_used ctx.com c.cl_meta then
			generate_require ctx (get_generated_class_path c) c.cl_meta
		else if not ctx.js_flatten && Meta.has Meta.InitPackage c.cl_meta then
			(match c.cl_path with
			| ([],_) -> ()
			| _ -> generate_package_create ctx c.cl_path)
	| TEnumDecl e when e.e_extern ->
		if Meta.has Meta.JsRequire e.e_meta && is_directly_used ctx.com e.e_meta then
			generate_require ctx e.e_path e.e_meta
	| TEnumDecl e -> generate_enum ctx e
	| TTypeDecl _ | TAbstractDecl _ -> ()

let set_current_class ctx c =
	ctx.current <- c

let alloc_ctx com es_version =
	let smap =
		if com.debug || Common.defined com Define.JsSourceMap || Common.defined com Define.SourceMap then
			Some {
				source_last_pos = unmapped;
				print_comma = false;
				output_last_col = 0;
				output_current_col = 0;
				sources = DynArray.create();
				sources_hash = Hashtbl.create 0;
				last_source = None;
				mappings = Rbuffer.create 16000;
				mapping_buf = Bytes.create 16000;
				mapping_pos = 0;
				current_expr = unmapped;
			}
		else
			None
	in
	let ctx = {
		com = com;
		buf = Rbuffer.create 16000;
		chan = None;
		packages = Hashtbl.create 0;
		paths = Array.make 256 None;
		smap = smap;
		js_modern = not (Common.defined com Define.JsClassic);
		js_flatten = not (Common.defined com Define.JsUnflatten);
		has_resolveClass = Common.has_feature com "Type.resolveClass";
		has_interface_check = Common.has_feature com "js.Boot.__interfLoop";
		es_version = es_version;
		statics = [];
		inits = [];
		current = null_class;
		tabs = "";
		in_value = None;
		in_loop = false;
		id_counter = 0;
		open_values = 0;
		recording = None;
		snapshots = [||];
		type_accessor = (fun _ -> die "" __LOC__);
		separator = false;
		found_expose = false;
		catch_vars = [];
		deprecation_context = DeprecationCheck.create_context com;
		log_type = lazy (List.find (fun t -> t_path t = (["haxe"],"Log")) com.types);
	} in

	ctx.type_accessor <- (fun t ->
		match t with
		| TEnumDecl ({ e_extern = true } as e) when not (Meta.has Meta.JsRequire e.e_meta) ->
			dot_path e.e_path
		| TClassDecl c ->
			let p = get_generated_class_path c in
			if (has_class_flag c CExtern) && not (Meta.has Meta.JsRequire c.cl_meta) then
				dot_path p
			else
				s_path ctx p
		| _ ->
			s_path ctx (t_path t)
	);
	ctx

let gen_single_expr ctx e expr =
	if expr then gen_expr ctx e else gen_value ctx e;
	let str = Rbuffer.unsafe_contents ctx.buf in
	Rbuffer.reset ctx.buf;
	ctx.id_counter <- 0;
	str

let generate com =
	(match com.js_gen with
	| Some g -> g()
	| None ->

	let es_version = get_es_version com in

	if es_version >= 6 then
		ES6Ctors.rewrite_ctors com;

	let ctx = alloc_ctx com es_version in
	Codegen.map_source_header com (fun s -> print ctx "// %s\n" s);
	if has_feature ctx "Class" || has_feature ctx "Type.getClassName" then add_feature ctx "js.Boot.isClass";
	if has_feature ctx "Enum" || has_feature ctx "Type.getEnumName" then add_feature ctx "js.Boot.isEnum";

	let nodejs = Common.raw_defined com "nodejs" in

	setup_kwds com;

	let exposed = begin
		let r = ref [] in
		List.iter (
			function
			| TClassDecl c ->
				let add s = r := s :: !r in
				let get_expose_path =
					match c.cl_kind with
					| KModuleFields m ->
						module_field_expose_path m.m_path
					| _ ->
						let path = dot_path c.cl_path in
						process_expose c.cl_meta (fun () -> path) add;
						fun f -> path ^ "." ^ f.cf_name
				in
				List.iter (fun f ->
					process_expose f.cf_meta (fun () -> get_expose_path f) add
				) c.cl_ordered_statics
			| _ -> ()
		) com.types;
		!r
	end in
	let anyExposed = exposed <> [] in
	let exposedObject = { os_name = ""; os_fields = [] } in
	let toplevelExposed = ref [] in
	if anyExposed then begin
		let exportMap = Hashtbl.create 0 in
		List.iter (fun path ->
			let parts = ExtString.String.nsplit path "." in
			let rec loop p pre =
				match p with
				| f :: g :: ls ->
					let path = match pre with "" -> f | pre -> (pre ^ "." ^ f) in
					if not (Hashtbl.mem exportMap path) then (
						let elts = { os_name = f; os_fields = [] } in
						Hashtbl.add exportMap path elts;
						let cobject = match pre with "" -> exposedObject | pre -> Hashtbl.find exportMap pre in
						cobject.os_fields <- elts :: cobject.os_fields
					);
					loop (g :: ls) path;
				| f :: [] when pre = "" ->
					toplevelExposed := f :: !toplevelExposed;
				| _ -> ()
			in
			loop parts ""
		) exposed
	end;

	let include_files = List.rev com.include_files in

	List.iter (fun file ->
		match file with
		| path, "top" ->
			let file_content = Std.input_file ~bin:true (fst file) in
			print ctx "%s\n;" file_content;
			()
		| _ -> ()
	) include_files;

	let defined_global_value = Common.defined_value_safe com Define.JsGlobal in

	let defined_global = defined_global_value <> "" in

	let rec typeof_join = function
	| x :: [] -> x
	| x :: l -> "typeof " ^ x ^ " != \"undefined\" ? " ^ x ^ " : " ^ (typeof_join l)
	| _ -> ""
	in

	let var_exports = (
		"$hx_exports",
		typeof_join (if defined_global then ["exports"; defined_global_value] else ["exports"; "window"; "self"; "this"])
	) in

	let var_global = (
		"$global",
		typeof_join (if defined_global then [defined_global_value] else ["window"; "global"; "self"; "this"])
	) in

	let closureArgs = [var_global] in
	let closureArgs = if (anyExposed && not (Common.defined com Define.ShallowExpose)) then
		var_exports :: closureArgs
	else
		closureArgs
	in
	(* Provide console for environments that may not have it. *)
	let closureArgs = if ctx.es_version < 5 then
		("console", typeof_join ["console"; "{log:function(){}}"]) :: closureArgs
	else
		closureArgs
	in

	if nodejs then
		(* Add node globals to pseudo-keywords, so they are not shadowed by local vars *)
		List.iter (Keywords.add kwds2) [ "global"; "process"; "__filename"; "__dirname"; "module" ];

	if (anyExposed && ((Common.defined com Define.ShallowExpose) || not ctx.js_modern)) then (
		print ctx "var %s = %s" (fst var_exports) (snd var_exports);
		ctx.separator <- true;
		newline ctx
	);

	if ctx.js_modern then begin
		(* Wrap output in a closure *)
		print ctx "(function (%s) { \"use strict\"" (String.concat ", " (List.map fst closureArgs));
		newline ctx;
	end;

	let rec print_obj f root = (
		let path = root ^ (path_to_brackets f.os_name) in
		print ctx "%s = %s || {}" path path;
		ctx.separator <- true;
		newline ctx;
		concat ctx ";" (fun g -> print_obj g path) f.os_fields
	)
	in
	List.iter (fun f -> print_obj f "$hx_exports") exposedObject.os_fields;

	List.iter (fun file ->
		match file with
		| path, "closure" ->
			let file_content = Std.input_file ~bin:true (fst file) in
			print ctx "%s\n;" file_content;
			()
		| _ -> ()
	) include_files;

	(* If ctx.js_modern, console is defined in closureArgs. *)
	if (not ctx.js_modern) && (ctx.es_version < 5) then
		add_feature ctx "js.Lib.global"; (* console polyfill will check console from $global *)

	if (not ctx.js_modern) then
		print ctx "var %s = %s;\n" (fst var_global) (snd var_global);

	if (not ctx.js_modern) && (ctx.es_version < 5) then
		spr ctx "var console = $global.console || {log:function(){}};\n";

	let enums_as_objects = not (Common.defined com Define.JsEnumsAsArrays) in

	(* TODO: fix $estr *)
	let vars = [] in
	let vars = (if ctx.has_resolveClass || (not enums_as_objects && has_feature ctx "Type.resolveEnum") then ("$hxClasses = " ^ (if ctx.js_modern then "{}" else "$hxClasses || {}")) :: vars else vars) in
	let vars = if has_feature ctx "has_enum"
		then ("$estr = function() { return " ^ (ctx.type_accessor (TClassDecl { null_class with cl_path = ["js"],"Boot" })) ^ ".__string_rec(this,''); }") :: vars
		else vars in
	let vars = if (enums_as_objects && (has_feature ctx "has_enum" || has_feature ctx "Type.resolveEnum")) then "$hxEnums = $hxEnums || {}" :: vars else vars in
	let vars,has_dollar_underscore =
		if List.exists (function TEnumDecl { e_extern = false } -> true | _ -> false) com.types then
			"$_" :: vars,ref true
		else
			vars,ref false
	in
	(match List.rev vars with
	| [] -> ()
	| vl ->
		print ctx "var %s" (String.concat "," vl);
		ctx.separator <- true;
		newline ctx
	);
	if ctx.es_version < 6 && List.exists (function TClassDecl ({ cl_super = Some _ } as c) -> not (has_class_flag c CExtern) | _ -> false) com.types then begin
		let extend_code =
			"function $extend(from, fields) {\n" ^
			(
				if ctx.es_version < 5 then
					"	function Inherit() {} Inherit.prototype = from; var proto = new Inherit();\n"
				else
					"	var proto = Object.create(from);\n"
			) ^
			"	for (var name in fields) proto[name] = fields[name];\n" ^
			"	if( fields.toString !== Object.prototype.toString ) proto.toString = fields.toString;\n" ^
			"	return proto;\n" ^
			"}\n"
		in
		spr ctx extend_code
	end;
	List.iter (generate_type ctx) com.types;
	let rec chk_features e =
		if is_dynamic_iterator ctx e then add_feature ctx "use.$iterator";
		match e.eexpr with
		| TField (_,FClosure _) ->
			add_feature ctx "use.$bind"
		| TCall ({ eexpr = TField (_,f) } as ef, []) when field_name f = "iterator" && is_dynamic_iterator ctx ef ->
			add_feature ctx "use.$getIterator";
		| _ ->
			Type.iter chk_features e
	in
	List.iter chk_features ctx.inits;
	List.iter (fun (_,_,e) -> chk_features e) ctx.statics;
	if has_feature ctx "use.$iterator" then begin
		add_feature ctx "use.$bind";
		let array_iterator = s_path ctx (["haxe"; "iterators"], "ArrayIterator") in
		print ctx "function $iterator(o) { if( o instanceof Array ) return function() { return new %s(o); }; return typeof(o.iterator) == 'function' ? $bind(o,o.iterator) : o.iterator; }" array_iterator;
		newline ctx;
	end;
	if has_feature ctx "use.$keyValueIterator" then begin
		add_feature ctx "use.$bind";
		print ctx "function $keyValueIterator(o) { if( o instanceof Array ) return function() { return HxOverrides.keyValueIter(o); }; return typeof(o.keyValueIterator) == 'function' ? $bind(o,o.keyValueIterator) : o.keyValueIterator; }";
		newline ctx;
	end;
	if has_feature ctx "use.$getIterator" then begin
		let array_iterator = s_path ctx (["haxe"; "iterators"], "ArrayIterator") in
		print ctx "function $getIterator(o) { if( o instanceof Array ) return new %s(o); else return o.iterator(); }" array_iterator;
		newline ctx;
	end;
	if has_feature ctx "use.$getKeyValueIterator" then begin
		print ctx "function $getKeyValueIterator(o) { if( o instanceof Array ) return HxOverrides.keyValueIter(o); else return o.keyValueIterator(); }";
		newline ctx;
	end;
	if has_feature ctx "use.$bind" then begin
		add_feature ctx "$global.$haxeUID";
		if not !has_dollar_underscore then begin
			print ctx "var $_";
			newline ctx;
			has_dollar_underscore := true
		end;
		(if ctx.es_version < 5 then
			print ctx "function $bind(o,m) { if( m == null ) return null; if( m.__id__ == null ) m.__id__ = $global.$haxeUID++; var f; if( o.hx__closures__ == null ) o.hx__closures__ = {}; else f = o.hx__closures__[m.__id__]; if( f == null ) { f = function(){ return f.method.apply(f.scope, arguments); }; f.scope = o; f.method = m; o.hx__closures__[m.__id__] = f; } return f; }"
		else
			print ctx "function $bind(o,m) { if( m == null ) return null; if( m.__id__ == null ) m.__id__ = $global.$haxeUID++; var f; if( o.hx__closures__ == null ) o.hx__closures__ = {}; else f = o.hx__closures__[m.__id__]; if( f == null ) { f = m.bind(o); o.hx__closures__[m.__id__] = f; } return f; }"
		);
		newline ctx;
	end;
	if has_feature ctx "use.$arrayPush" then begin
		print ctx "function $arrayPush(x) { return this.push(x); }";
		newline ctx
	end;
	if has_feature ctx "$global.$haxeUID" then begin
		add_feature ctx "js.Lib.global";
		print ctx "$global.$haxeUID |= 0;\n";
	end;
	if not !has_dollar_underscore && has_feature ctx "thisForCallWithRestArgs" then begin
		print ctx "var $_";
		newline ctx;
		has_dollar_underscore := true
	end;
	List.iter (gen_block_element ~newline_after:true ~keep_blocks:(ctx.es_version >= 6) ctx) (List.rev ctx.inits);
	List.iter (generate_static ctx) (List.rev ctx.statics);
	(match com.main with
	| None -> ()
	| Some e -> gen_expr ctx e; newline ctx);
	if ctx.js_modern then begin
		let closureArgs =
			if has_feature ctx "js.Lib.global" || defined_global then
				closureArgs
			else
				(* no need for `typeof window != "undefined" ? window : typeof global != "undefined" ? <...>` *)
				match List.rev closureArgs with
					| (global_name,global_value) :: rest ->
						List.rev ((global_name,"{}") :: rest)
					| _ ->
						closureArgs
		in
		print ctx "})(%s)" (String.concat ", " (List.map snd closureArgs));
		newline ctx;
	end;

	if (anyExposed && (Common.defined com Define.ShallowExpose)) then (
		List.iter (fun f ->
			print ctx "var %s = $hx_exports%s" f.os_name (path_to_brackets f.os_name);
			ctx.separator <- true;
			newline ctx
		) exposedObject.os_fields;
		List.iter (fun f ->
			print ctx "var %s = $hx_exports%s" f (path_to_brackets f);
			ctx.separator <- true;
			newline ctx
		) !toplevelExposed
	);

	(match ctx.smap with
	| Some smap -> write_mappings ctx smap
	| None -> try Sys.remove (com.file ^ ".map") with _ -> ());
	flush ctx;
	Option.may (fun chan -> close_out chan) ctx.chan
	)

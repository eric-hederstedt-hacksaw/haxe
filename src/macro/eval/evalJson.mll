{
open EvalValue

(* Scalars and array storage are safe to build during parsing. Object creation
   registers names, so defer it until the entire input has been accepted. *)
exception Fallback

type t =
	| Value of value
	| Array of int * t list
	| Object of (string * t) list

let make_array len rev =
	(* Fill ready arrays backwards instead of reversing and retaining the
	   list. Defer arrays containing objects to preserve registration order,
	   and oversized allocations so malformed input can still fall back. *)
	if len > Sys.max_array_length || List.exists (function Value _ -> false | _ -> true) rev then
		Array (len,List.rev rev)
	else begin
		let a = Array.make len vnull in
		let rec fill i = function
			| [] -> ()
			| Value v :: rest -> a.(i) <- v; fill (i - 1) rest
			| _ -> assert false
		in
		fill (len - 1) rev;
		Value (EvalEncode.encode_array_a a)
	end

let integer_value i =
	if Int32.to_int (Int32.of_int i) = i then vint i else vfloat (float_of_int i)

let number decimal lexbuf =
	let first = lexbuf.Lexing.lex_start_pos in
	let last = lexbuf.Lexing.lex_curr_pos in
	let bytes = lexbuf.Lexing.lex_buffer in
	let negative = Bytes.get bytes first = '-' in
	let first = if negative then first + 1 else first in
	(* 16 digits fit in a 63-bit int. With a decimal point we have at
	   most 15 digits, so both operands are exact and only division rounds. *)
	if Sys.word_size = 64 && last - first <= 16 then begin
		let n = ref 0 and scale = ref 0 in
		for i = first to last - 1 do
			match Bytes.get bytes i with
			| '.' -> scale := 1
			| c ->
				n := !n * 10 + Char.code c - Char.code '0';
				scale := !scale * 10
		done;
		if decimal then
			let f = float_of_int !n in
			vfloat ((if negative then -.f else f) /. float_of_int !scale)
		else
			integer_value (if negative then - !n else !n)
	end else
		let s = Lexing.lexeme lexbuf in
		if decimal then vfloat (float_of_string s) else
		match int_of_string_opt s with
		| Some i -> integer_value i
		| None -> vfloat (float_of_string s)

let powers_of_ten = [|1.;10.;100.;1e3;1e4;1e5;1e6;1e7;1e8;1e9;1e10;1e11;1e12;1e13;1e14|]

(* After the first array element, scan compact runs of short numbers in
   one pass. Keep the same 16-byte bound as [number]. Resume the lexer
   before the comma unless the entire next element is recognized. *)
let rec number_run array lexbuf len acc sep =
	let bytes = lexbuf.Lexing.lex_buffer in
	let stop = lexbuf.Lexing.lex_buffer_len in
	let pos = sep + 1 in
	if pos >= stop || Bytes.get bytes sep <> ',' then begin
		lexbuf.Lexing.lex_curr_pos <- sep;
		array len acc lexbuf
	end else
	let negative = Bytes.get bytes pos = '-' in
	let first = if negative then pos + 1 else pos in
	let i = ref first and n = ref 0 and dot = ref (-1) in
	while !i < stop && !i - first < 16 && (match Bytes.get bytes !i with
		| '0'..'9' as c -> n := !n * 10 + Char.code c - Char.code '0'; true
		| '.' when !dot < 0 -> dot := !i; true
		| _ -> false)
	do incr i done;
	let last = !i in
	let dot = if !dot < 0 then last else !dot in
	(* Require an integer part without leading zeros and a digit after a dot. *)
	if dot = first || last = dot + 1 || last = stop ||
			(dot > first + 1 && Bytes.get bytes first = '0') ||
			(match Bytes.get bytes last with ',' | ']' -> false | _ -> true) then begin
		lexbuf.Lexing.lex_curr_pos <- sep;
		array len acc lexbuf
	end else
	let v = if last = dot then integer_value (if negative then - !n else !n) else
		let f = float_of_int !n in
		vfloat ((if negative then -.f else f) /. powers_of_ten.(last - dot - 1))
	in
	let acc = Value v :: acc in
	if Bytes.get bytes last = ']' then begin
		lexbuf.Lexing.lex_curr_pos <- last + 1;
		make_array (len + 1) acc
	end else
		number_run array lexbuf (len + 1) acc last
}

let space = [' ' '\t' '\r' '\n']
let digit = ['0'-'9']
let nonzero = ['1'-'9'] digit*
let integer = '-'? ('0' | nonzero)
let decimal = integer '.' digit+
(* JsonParser can return an Int for 1e1 and rejects exponents on zero. *)
let exponent = '-'? nonzero '.' digit+ ['e' 'E'] ['+' '-']? digit+

(* Match complete UTF-8 scalars only. Escapes and malformed input go to
   JsonParser for its exact decoding and diagnostics. *)
let trail = ['\128'-'\191']
let scalar =
	[^ '"' '\\' '\128'-'\255']
	| ['\194'-'\223'] trail
	| ('\224' ['\160'-'\191'] | ['\225'-'\236' '\238'-'\239'] trail | '\237' ['\128'-'\159']) trail
	| ('\240' ['\144'-'\191'] | ['\241'-'\243'] trail | '\244' ['\128'-'\143']) trail trail

rule value = parse
	| space+ { value lexbuf }
	| "null" { Value vnull }
	| "true" { Value vtrue }
	| "false" { Value vfalse }
	| '"' (scalar* as s) '"' { Value (EvalEncode.encode_string s) }
	| integer { Value (number false lexbuf) }
	| decimal { Value (number true lexbuf) }
	| exponent as s { Value (vfloat (float_of_string s)) }
	| '[' space* ']' { Value (EvalEncode.encode_array_a [||]) }
	| '[' {
		let v = value lexbuf in
		if Sys.word_size = 64 then number_run array lexbuf 1 [v] lexbuf.Lexing.lex_curr_pos
		else array 1 [v] lexbuf
	}
	| '{' space* '}' { Object [] }
	| '{' { field [] lexbuf }
	| _ | eof { raise Fallback }

and array len acc = parse
	| space* ',' { array (len + 1) (value lexbuf :: acc) lexbuf }
	| space* ']' { make_array len acc }
	| _ | eof { raise Fallback }

and field acc = parse
	| space* '"' (scalar* as name) '"' space* ':' {
		let v = value lexbuf in
		object_sep ((name,v) :: acc) lexbuf
	}
	| _ | eof { raise Fallback }

and object_sep acc = parse
	| space* ',' { field acc lexbuf }
	| space* '}' { Object (List.rev acc) }
	| _ | eof { raise Fallback }

and finish = parse
	| space* eof { () }
	| _ { raise Fallback }

{
let parse s =
	(* This lexbuf never escapes or refills, so it can read the original
	   string without copying the entire input into another buffer. *)
	let lexbuf = Lexing.from_string ~with_positions:false "" in
	lexbuf.Lexing.lex_buffer <- Bytes.unsafe_of_string s;
	lexbuf.Lexing.lex_buffer_len <- String.length s;
	let json = value lexbuf in
	finish lexbuf;
	json
}

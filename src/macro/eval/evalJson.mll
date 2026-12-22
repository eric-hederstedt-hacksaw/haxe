{
open Json

(* Read unescaped JSON directly from the input bytes. Build the tree before
   registering any eval field names so falling back has no side effects. *)
exception Fallback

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
			JFloat ((if negative then -.f else f) /. float_of_int !scale)
		else
			JInt (if negative then - !n else !n)
	end else
		let s = Lexing.lexeme lexbuf in
		if decimal then JFloat (float_of_string s) else
		match int_of_string_opt s with
		| Some i -> JInt i
		| None -> JFloat (float_of_string s)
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
	| "null" { JNull }
	| "true" { JBool true }
	| "false" { JBool false }
	| '"' (scalar* as s) '"' { JString s }
	| integer { number false lexbuf }
	| decimal { number true lexbuf }
	| exponent as s { JFloat (float_of_string s) }
	| '[' space* ']' { JArray [] }
	| '[' { array [value lexbuf] lexbuf }
	| '{' space* '}' { JObject [] }
	| '{' { field [] lexbuf }
	| _ | eof { raise Fallback }

and array acc = parse
	| space* ',' { array (value lexbuf :: acc) lexbuf }
	| space* ']' { JArray (List.rev acc) }
	| _ | eof { raise Fallback }

and field acc = parse
	| space* '"' (scalar* as name) '"' space* ':' {
		let v = value lexbuf in
		object_sep ((name,v) :: acc) lexbuf
	}
	| _ | eof { raise Fallback }

and object_sep acc = parse
	| space* ',' { field acc lexbuf }
	| space* '}' { JObject (List.rev acc) }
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

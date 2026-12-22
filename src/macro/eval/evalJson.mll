{
open Json

(* Read unescaped JSON directly from the input bytes. Build the tree before
   registering any eval field names so falling back has no side effects. *)
exception Fallback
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
	| integer as s {
		match int_of_string_opt s with
		| Some i -> JInt i
		| None -> JFloat (float_of_string s)
	}
	| (decimal | exponent) as s { JFloat (float_of_string s) }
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
	let lexbuf = Lexing.from_string ~with_positions:false s in
	let json = value lexbuf in
	finish lexbuf;
	json
}

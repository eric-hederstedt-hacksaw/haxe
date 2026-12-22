let uppercase s =
	let bytes = Bytes.of_string s in
	Bytes.iteri
		(fun idx char ->
			let code = Char.code char in
			if 97 <= code && code <= 122 then
				Bytes.set bytes idx (Char.chr (code - 32))
		)
		bytes;
	Bytes.to_string bytes

let capitalize s =
	if String.length s = 0 then ""
	else
		let bytes = Bytes.of_string s in
		let code = Char.code (Bytes.get bytes 0) in
		if 97 <= code && code <= 122 then
			Bytes.set bytes 0 (Char.chr (code - 32));
		Bytes.to_string bytes

let starts_uppercase_identifier x =
	if String.length x = 0 then
		raise (Invalid_argument "Identifier name must not be empty")
	else
		let rec loop p =
			match String.unsafe_get x p with
			| 'A'..'Z' -> true
			| '_' -> p + 1 < String.length x && loop (p + 1)
			| _ -> false
		in
		loop 0

let check_uppercase x =
	if String.length x = 0 then
		failwith "empty part"
	else if not (starts_uppercase_identifier x) then
		failwith "Class name must start with an uppercase letter"

let rec find_escape s len i =
	if i = len then i else
	match s.[i] with
	| '\000'..'\031' | '"' | '\\' -> i
	| _ -> find_escape s len (i + 1)

(* Subtraction sets a high bit for bytes below 32 or equal to quote or
   backslash (zero after xor). Only test ASCII lanes. A borrow can flag
   another byte in the same word, so locate the exact escape bytewise. *)
let rec next_escape s len i =
	if i + 8 > len then find_escape s len i else
	let open Int64 in
	let w = Bytes.get_int64_ne (Bytes.unsafe_of_string s) i in
	let control = sub w 0x2020202020202020L in
	let quote = sub (logxor w 0x2222222222222222L) 0x0101010101010101L in
	let slash = sub (logxor w 0x5C5C5C5C5C5C5C5CL) 0x0101010101010101L in
	let ascii = logand (lognot w) 0x8080808080808080L in
	if logand ascii (logor control (logor quote slash)) = 0L then
		next_escape s len (i + 8)
	else
		find_escape s len i

let add_escape b c =
	Buffer.add_uint16_le b (Char.code '\\' lor (Char.code c lsl 8))

(* Copy unescaped spans at once. The last source-map chunk can be shorter
   than its backing string, so only scan up to len. *)
let rec add_escaped_from hex b s len start i =
	if i > start then Buffer.add_substring b s start (i - start);
	if i < len then begin
		begin match s.[i] with
		| '\n' -> add_escape b 'n'
		| '\t' -> add_escape b 't'
		| '\r' -> add_escape b 'r'
		| ('"' | '\\') as c -> add_escape b c
		| c when hex -> Buffer.add_string b (Printf.sprintf "\\x%.2X" (int_of_char c))
		| c -> Buffer.add_char b c
		end;
		add_escaped_from hex b s len (i + 1) (next_escape s len (i + 1))
	end

let add_escaped ?(hex=true) b s len =
	if len > 0 then add_escaped_from hex b s len 0 (next_escape s len 0)

let s_escape ?(hex=true) s =
	let len = String.length s in
	let first = next_escape s len 0 in
	if first = len then s else
	let b = Buffer.create len in
	add_escaped_from hex b s len 0 first;
	Buffer.contents b

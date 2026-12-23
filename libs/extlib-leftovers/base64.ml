(*
 * Base64 - Base64 codec
 * Copyright (C) 2003 Nicolas Cannasse
 *
 * This library is free software; you can redistribute it and/or
 * modify it under the terms of the GNU Lesser General Public
 * License as published by the Free Software Foundation; either
 * version 2.1 of the License, or (at your option) any later version,
 * with the special exception on linking described in file LICENSE.
 *
 * This library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the GNU
 * Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public
 * License along with this library; if not, write to the Free Software
 * Foundation, Inc., 59 Temple Place, Suite 330, Boston, MA  02111-1307  USA
 *)

open ExtBytes

exception Invalid_char
exception Invalid_table

external unsafe_char_of_int : int -> char = "%identity"

type encoding_table = char array
type decoding_table = int array

let chars = [|
  'A';'B';'C';'D';'E';'F';'G';'H';'I';'J';'K';'L';'M';'N';'O';'P';
  'Q';'R';'S';'T';'U';'V';'W';'X';'Y';'Z';'a';'b';'c';'d';'e';'f';
  'g';'h';'i';'j';'k';'l';'m';'n';'o';'p';'q';'r';'s';'t';'u';'v';
  'w';'x';'y';'z';'0';'1';'2';'3';'4';'5';'6';'7';'8';'9';'+';'/'
|]

let make_decoding_table tbl =
  if Array.length tbl <> 64 then raise Invalid_table;
  let d = Array.make 256 (-1) in
  for i = 0 to 63 do
    Array.unsafe_set d (int_of_char (Array.unsafe_get tbl i)) i;
  done;
  d

let inv_chars = make_decoding_table chars

let encode ?(tbl=chars) ch =
  if Array.length tbl <> 64 then raise Invalid_table;
  let data = ref 0 in
  let count = ref 0 in
  let flush() =
    if !count > 0 then begin
      let d = (!data lsl (6 - !count)) land 63 in
      IO.write ch (Array.unsafe_get tbl d);
    end;    
  in
  let write c =
    let c = int_of_char c in
    data := (!data lsl 8) lor c;
    count := !count + 8;
    while !count >= 6 do
      count := !count - 6;
      let d = (!data asr !count) land 63 in
      IO.write ch (Array.unsafe_get tbl d)
    done;
  in
  let output s p l =
    for i = p to p + l - 1 do
      write (Bytes.unsafe_get s i)
    done;
    l
  in
  IO.create_out ~write ~output
    ~flush:(fun () -> flush(); IO.flush ch)
    ~close:(fun() -> flush(); IO.close_out ch)

let decode ?(tbl=inv_chars) ch =
  if Array.length tbl <> 256 then raise Invalid_table;
  let data = ref 0 in
  let count = ref 0 in
  let rec fetch() =
    if !count >= 8 then begin
      count := !count - 8;
      let d = (!data asr !count) land 0xFF in
      unsafe_char_of_int d
    end else
      let c = int_of_char (IO.read ch) in
      let c = Array.unsafe_get tbl c in
      if c = -1 then raise Invalid_char;
      data := (!data lsl 6) lor c;
      count := !count + 6;
      fetch()
  in
  let read = fetch in
  let input s p l =
    let i = ref 0 in
    try
      while !i < l do
        Bytes.unsafe_set s (p + !i) (fetch());
        incr i;
      done;
      l
    with
      IO.No_more_input when !i > 0 ->
        !i
  in
  let close() =
    count := 0;
    IO.close_in ch
  in
  IO.create_in ~read ~input ~close

let str_encode ?(tbl=chars) s =
  if Array.length tbl <> 64 then raise Invalid_table;
  (* Whole strings have a known output length. Encode triples directly,
     leaving the final group unpadded just like the streaming encoder. *)
  let len = String.length s in
  let size = (len * 4 + 2) / 3 in
  if size > Sys.max_string_length then failwith "Buffer.add: cannot grow buffer";
  let out = Bytes.create size in
  let put i bits = Bytes.set out i tbl.(bits land 63) in
  let rec loop i j =
    if i + 3 <= len then begin
      let bits = (Char.code s.[i] lsl 16) lor (Char.code s.[i+1] lsl 8) lor Char.code s.[i+2] in
      put j (bits lsr 18);
      put (j+1) (bits lsr 12);
      put (j+2) (bits lsr 6);
      put (j+3) bits;
      loop (i+3) (j+4)
    end else if i < len then begin
      let bits = (Char.code s.[i] lsl 8) lor (if i + 1 < len then Char.code s.[i+1] else 0) in
      put j (bits lsr 10);
      put (j+1) (bits lsr 4);
      if i + 1 < len then put (j+2) (bits lsl 2)
    end
  in
  loop 0 0;
  out

let str_decode ?(tbl=inv_chars) s =
  let ch = decode ~tbl (IO.input_bytes s) in
  IO.nread_string ch ((Bytes.length s * 6) / 8)

let encode_string ?(tbl=chars) s =
  Bytes.unsafe_to_string (str_encode ~tbl s)

let decode_string ?(tbl=inv_chars) s =
  let ch = decode ~tbl (IO.input_string s) in
  IO.nread_string ch ((String.length s * 6) / 8)

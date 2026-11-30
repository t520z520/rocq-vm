(* Native OCaml Bytes.t + Int64.t backing store for FastMem.
   Strictly used by the extracted executable runner (src/Exec/). *)

type t = {
  base : int64;
  size : int64;
  data : bytes;
}

let create (base : int64) (size : int64) : t =
  let len = Int64.to_int size in
  { base; size; data = Bytes.make (max 0 len) '\000' }

let read_byte (m : t) (addr : int64) : int =
  let off = Int64.sub addr m.base in
  if Int64.compare off 0L >= 0 && Int64.compare off m.size < 0 then
    Char.code (Bytes.unsafe_get m.data (Int64.to_int off))
  else
    0

let write_byte (m : t) (addr : int64) (b : int) : t =
  let off = Int64.sub addr m.base in
  if Int64.compare off 0L >= 0 && Int64.compare off m.size < 0 then
    Bytes.unsafe_set m.data (Int64.to_int off) (Char.chr (b land 0xFF));
  m

let load_file (m : t) (addr : int64) (path : string) : t =
  let ic = open_in_bin path in
  let flen = in_channel_length ic in
  let off = Int64.to_int (Int64.sub addr m.base) in
  let cap = Bytes.length m.data - off in
  let n = min flen (max 0 cap) in
  if n > 0 && off >= 0 then
    really_input ic m.data off n;
  close_in ic;
  m

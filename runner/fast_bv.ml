(* Native OCaml Int64.t backend for stdpp.bitvector.bv (widths <= 64).
   Strictly used by the extracted executable runner (src/Exec/). *)

let mask (n : int) : int64 =
  if n <= 0 then 0L
  else if n >= 64 then -1L
  else Int64.sub (Int64.shift_left 1L n) 1L

let of_int64 (n : int) (v : int64) : int64 =
  Int64.logand v (mask n)

let sign_extend_i64 (src_n : int) (dst_n : int) (v : int64) : int64 =
  if src_n <= 0 then 0L
  else if src_n >= 64 then of_int64 dst_n v
  else
    let shift = 64 - src_n in
    let sx = Int64.shift_right (Int64.shift_left v shift) shift in
    of_int64 dst_n sx

let bv_add (n : int) (x : int64) (y : int64) : int64 =
  of_int64 n (Int64.add x y)

let bv_sub (n : int) (x : int64) (y : int64) : int64 =
  of_int64 n (Int64.sub x y)

let bv_mul (n : int) (x : int64) (y : int64) : int64 =
  of_int64 n (Int64.mul x y)

let bv_and (_n : int) (x : int64) (y : int64) : int64 =
  Int64.logand x y

let bv_or (_n : int) (x : int64) (y : int64) : int64 =
  Int64.logor x y

let bv_xor (_n : int) (x : int64) (y : int64) : int64 =
  Int64.logxor x y

let bv_not (n : int) (x : int64) : int64 =
  of_int64 n (Int64.lognot x)

let bv_shiftl (n : int) (x : int64) (y : int64) : int64 =
  if Int64.compare y 64L >= 0 || Int64.compare y 0L < 0 then 0L
  else of_int64 n (Int64.shift_left x (Int64.to_int y))

let bv_shiftr (_n : int) (x : int64) (y : int64) : int64 =
  if Int64.compare y 64L >= 0 || Int64.compare y 0L < 0 then 0L
  else Int64.shift_right_logical x (Int64.to_int y)

let bv_ashiftr (n : int) (x : int64) (y : int64) : int64 =
  let sx = sign_extend_i64 n 64 x in
  let sh =
    if Int64.compare y 64L >= 0 || Int64.compare y 0L < 0 then 63
    else Int64.to_int y
  in
  of_int64 n (Int64.shift_right sx sh)

let bv_extract (_n : int) (s : int) (l : int) (b : int64) : int64 =
  if s >= 64 then 0L
  else of_int64 l (Int64.shift_right_logical b s)

let bv_concat (n : int) (_n1 : int) (n2 : int) (b1 : int64) (b2 : int64) : int64 =
  let hi = if n2 >= 64 then 0L else Int64.shift_left b1 n2 in
  of_int64 n (Int64.logor hi b2)

let bv_zero_extend (_n : int) (z : int) (b : int64) : int64 =
  of_int64 z b

let bv_sign_extend (n : int) (z : int) (b : int64) : int64 =
  sign_extend_i64 n z b

let bv_bit (_n : int) (b : int64) (i : int) : bool =
  if i < 0 || i >= 64 then false
  else not (Int64.equal (Int64.logand (Int64.shift_right_logical b i) 1L) 0L)

let bv_set_bit (n : int) (b : int64) (i : int) (v : bool) : int64 =
  if i < 0 || i >= 64 then b
  else
    let m = Int64.shift_left 1L i in
    if v then of_int64 n (Int64.logor b m)
    else of_int64 n (Int64.logand b (Int64.lognot m))

let bv_set_field (n : int) (w : int) (dst : int64) (lo : int) (src : int64) : int64 =
  if lo < 0 || lo >= 64 then dst
  else
    let m = Int64.shift_left (mask w) lo in
    let cleared = Int64.logand dst (Int64.lognot m) in
    let shifted = Int64.shift_left (of_int64 w src) lo in
    of_int64 n (Int64.logor cleared shifted)

let bv_eq (_n : int) (x : int64) (y : int64) : bool =
  Int64.equal x y

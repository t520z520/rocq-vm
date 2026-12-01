From Stdlib Require Import Extraction ExtrOcamlBasic.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import BitOps.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import FastMem Runner.

Set Extraction Output Directory "runner/extracted".

(** ** Native OCaml [Int64.t] Extraction for [stdpp.bitvector.bv]

    Keeps [Z] arbitrary-precision (required by [FloatFlocq]), while extracting
    [bv n] (all architectural widths <= 64) to unboxed-capable OCaml [int64]
    via [runner/fast_bv.ml]. *)

Extract Inductive bv => "int64" [
  "(let rec i64_p = function XH -> 1L | XO p -> Int64.shift_left (i64_p p) 1 | XI p -> Int64.logor (Int64.shift_left (i64_p p) 1) 1L in
    fun u -> match u with Z0 -> 0L | Zpos p -> i64_p p | Zneg p -> Int64.neg (i64_p p))"
]
"(let rec p_i64 v =
    if Int64.equal v 1L then XH
    else if Int64.equal (Int64.logand v 1L) 0L then XO (p_i64 (Int64.shift_right_logical v 1))
    else XI (p_i64 (Int64.shift_right_logical v 1))
  in
  let z_u64 v = if Int64.equal v 0L then Z0 else Zpos (p_i64 v) in
  fun f x -> f (z_u64 x))".

Extract Constant Z_to_bv =>
  "(let rec i_p = function XH -> 1 | XO p -> (i_p p) lsl 1 | XI p -> ((i_p p) lsl 1) lor 1 in
    let i_n = function N0 -> 0 | Npos p -> i_p p in
    let rec i64_p = function XH -> 1L | XO p -> Int64.shift_left (i64_p p) 1 | XI p -> Int64.logor (Int64.shift_left (i64_p p) 1) 1L in
    let i64_z = function Z0 -> 0L | Zpos p -> i64_p p | Zneg p -> Int64.neg (i64_p p) in
    fun n z -> Fast_bv.of_int64 (i_n n) (i64_z z))".

Extract Constant bv_eq_dec =>
  "(fun _ x y -> Int64.equal x y)".

Extract Constant bv_add =>
  "(let rec i_p = function XH -> 1 | XO p -> (i_p p) lsl 1 | XI p -> ((i_p p) lsl 1) lor 1 in
    let i_n = function N0 -> 0 | Npos p -> i_p p in
    fun n x y -> Fast_bv.bv_add (i_n n) x y)".

Extract Constant bv_sub =>
  "(let rec i_p = function XH -> 1 | XO p -> (i_p p) lsl 1 | XI p -> ((i_p p) lsl 1) lor 1 in
    let i_n = function N0 -> 0 | Npos p -> i_p p in
    fun n x y -> Fast_bv.bv_sub (i_n n) x y)".

Extract Constant bv_mul =>
  "(let rec i_p = function XH -> 1 | XO p -> (i_p p) lsl 1 | XI p -> ((i_p p) lsl 1) lor 1 in
    let i_n = function N0 -> 0 | Npos p -> i_p p in
    fun n x y -> Fast_bv.bv_mul (i_n n) x y)".

Extract Constant bv_and => "(fun _ x y -> Int64.logand x y)".
Extract Constant bv_or  => "(fun _ x y -> Int64.logor x y)".
Extract Constant bv_xor => "(fun _ x y -> Int64.logxor x y)".

Extract Constant bv_not =>
  "(let rec i_p = function XH -> 1 | XO p -> (i_p p) lsl 1 | XI p -> ((i_p p) lsl 1) lor 1 in
    let i_n = function N0 -> 0 | Npos p -> i_p p in
    fun n x -> Fast_bv.bv_not (i_n n) x)".

Extract Constant bv_shiftl =>
  "(let rec i_p = function XH -> 1 | XO p -> (i_p p) lsl 1 | XI p -> ((i_p p) lsl 1) lor 1 in
    let i_n = function N0 -> 0 | Npos p -> i_p p in
    fun n x y -> Fast_bv.bv_shiftl (i_n n) x y)".

Extract Constant bv_shiftr =>
  "(fun _ x y -> Fast_bv.bv_shiftr 64 x y)".

Extract Constant bv_ashiftr =>
  "(let rec i_p = function XH -> 1 | XO p -> (i_p p) lsl 1 | XI p -> ((i_p p) lsl 1) lor 1 in
    let i_n = function N0 -> 0 | Npos p -> i_p p in
    fun n x y -> Fast_bv.bv_ashiftr (i_n n) x y)".

Extract Constant bv_zero_extend =>
  "(let rec i_p = function XH -> 1 | XO p -> (i_p p) lsl 1 | XI p -> ((i_p p) lsl 1) lor 1 in
    let i_n = function N0 -> 0 | Npos p -> i_p p in
    fun _ z b -> Fast_bv.bv_zero_extend 64 (i_n z) b)".

Extract Constant bv_sign_extend =>
  "(let rec i_p = function XH -> 1 | XO p -> (i_p p) lsl 1 | XI p -> ((i_p p) lsl 1) lor 1 in
    let i_n = function N0 -> 0 | Npos p -> i_p p in
    fun n z b -> Fast_bv.bv_sign_extend (i_n n) (i_n z) b)".

Extract Constant bv_extract =>
  "(let rec i_p = function XH -> 1 | XO p -> (i_p p) lsl 1 | XI p -> ((i_p p) lsl 1) lor 1 in
    let i_n = function N0 -> 0 | Npos p -> i_p p in
    fun _ s l b -> Fast_bv.bv_extract 64 (i_n s) (i_n l) b)".

Extract Constant bv_concat =>
  "(let rec i_p = function XH -> 1 | XO p -> (i_p p) lsl 1 | XI p -> ((i_p p) lsl 1) lor 1 in
    let i_n = function N0 -> 0 | Npos p -> i_p p in
    fun n _ n2 b1 b2 -> Fast_bv.bv_concat (i_n n) 64 (i_n n2) b1 b2)".

Extract Constant bv_add_Z =>
  "(let rec i_p = function XH -> 1 | XO p -> (i_p p) lsl 1 | XI p -> ((i_p p) lsl 1) lor 1 in
    let i_n = function N0 -> 0 | Npos p -> i_p p in
    let rec i64_p = function XH -> 1L | XO p -> Int64.shift_left (i64_p p) 1 | XI p -> Int64.logor (Int64.shift_left (i64_p p) 1) 1L in
    let i64_z = function Z0 -> 0L | Zpos p -> i64_p p | Zneg p -> Int64.neg (i64_p p) in
    fun n x y -> Fast_bv.bv_add (i_n n) x (i64_z y))".

Extract Constant bool_to_bv =>
  "(fun _ b -> if b then 1L else 0L)".

Extract Constant bv_bit =>
  "(let rec i_p = function XH -> 1 | XO p -> (i_p p) lsl 1 | XI p -> ((i_p p) lsl 1) lor 1 in
    let i_n = function N0 -> 0 | Npos p -> i_p p in
    fun _ b i -> Fast_bv.bv_bit 64 b (i_n i))".

Extract Constant bv_set_bit =>
  "(let rec i_p = function XH -> 1 | XO p -> (i_p p) lsl 1 | XI p -> ((i_p p) lsl 1) lor 1 in
    let i_n = function N0 -> 0 | Npos p -> i_p p in
    fun n b i v -> Fast_bv.bv_set_bit (i_n n) b (i_n i) v)".

Extract Constant bv_set_field =>
  "(let rec i_p = function XH -> 1 | XO p -> (i_p p) lsl 1 | XI p -> ((i_p p) lsl 1) lor 1 in
    let i_n = function N0 -> 0 | Npos p -> i_p p in
    fun n w dst lo src -> Fast_bv.bv_set_field (i_n n) (i_n w) dst (i_n lo) src)".

(** ** Native OCaml [Bytes.t] + [Int64.t] Extraction for [FastMem] *)

Extract Constant fast_mem => "Fast_mem.t".

Extract Constant fmem_create =>
  "(let rec i64_p = function XH -> 1L | XO p -> Int64.shift_left (i64_p p) 1 | XI p -> Int64.logor (Int64.shift_left (i64_p p) 1) 1L in
    let i64_z = function Z0 -> 0L | Zpos p -> i64_p p | Zneg p -> Int64.neg (i64_p p) in
    fun b s -> Fast_mem.create (i64_z b) (i64_z s))".

Extract Constant fmem_read_byte =>
  "(let rec i64_p = function XH -> 1L | XO p -> Int64.shift_left (i64_p p) 1 | XI p -> Int64.logor (Int64.shift_left (i64_p p) 1) 1L in
    let i64_z = function Z0 -> 0L | Zpos p -> i64_p p | Zneg p -> Int64.neg (i64_p p) in
    fun m a -> Int64.of_int (Fast_mem.read_byte m (i64_z a)))".

Extract Constant fmem_write_byte =>
  "(let rec i64_p = function XH -> 1L | XO p -> Int64.shift_left (i64_p p) 1 | XI p -> Int64.logor (Int64.shift_left (i64_p p) 1) 1L in
    let i64_z = function Z0 -> 0L | Zpos p -> i64_p p | Zneg p -> Int64.neg (i64_p p) in
    fun m a b -> Fast_mem.write_byte m (i64_z a) (Int64.to_int b))".

Extraction "rocq_vm.ml"
  qemu_virt_config
  init_exec_sys_state
  exec_sys_step
  exec_all_harts_halted
  exec_hart0_pc
  Z_to_byte
  byte_to_Z
  Z_to_word64.

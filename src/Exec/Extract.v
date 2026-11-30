From Stdlib Require Import Extraction ExtrOcamlBasic.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import FastMem Runner.

Set Extraction Output Directory "runner/extracted".

(** Map [FastMem] strictly inside the executable runner to OCaml's native
    [Bytes.t] + [Int64.t] flat buffer ([runner/fast_mem.ml]). *)
Extract Constant fast_mem => "Fast_mem.t".

Extract Constant fmem_create =>
  "(let rec i64_p = function XH -> 1L | XO p -> Int64.shift_left (i64_p p) 1 | XI p -> Int64.logor (Int64.shift_left (i64_p p) 1) 1L in
    let i64_z = function Z0 -> 0L | Zpos p -> i64_p p | Zneg p -> Int64.neg (i64_p p) in
    fun b s -> Fast_mem.create (i64_z b) (i64_z s))".

Extract Constant fmem_read_byte =>
  "(let rec i64_p = function XH -> 1L | XO p -> Int64.shift_left (i64_p p) 1 | XI p -> Int64.logor (Int64.shift_left (i64_p p) 1) 1L in
    let i64_z = function Z0 -> 0L | Zpos p -> i64_p p | Zneg p -> Int64.neg (i64_p p) in
    let rec p_of_i n = if n <= 1 then XH else if (n land 1) = 0 then XO (p_of_i (n lsr 1)) else XI (p_of_i (n lsr 1)) in
    let z_of_byte n = let v = n land 0xFF in if v = 0 then Z0 else Zpos (p_of_i v) in
    fun m a -> z_of_byte (Fast_mem.read_byte m (i64_z a)))".

Extract Constant fmem_write_byte =>
  "(let rec i64_p = function XH -> 1L | XO p -> Int64.shift_left (i64_p p) 1 | XI p -> Int64.logor (Int64.shift_left (i64_p p) 1) 1L in
    let i64_z = function Z0 -> 0L | Zpos p -> i64_p p | Zneg p -> Int64.neg (i64_p p) in
    fun m a b -> Fast_mem.write_byte m (i64_z a) (Int64.to_int (i64_z b)))".

Extraction "rocq_vm.ml"
  qemu_virt_config
  init_exec_sys_state
  exec_sys_step
  exec_all_harts_halted
  exec_hart0_pc
  Z_to_byte
  byte_to_Z
  Z_to_word64.

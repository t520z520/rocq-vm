From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From Riscv Require sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import FloatOps.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

(* SailStdpp uses stdpp bitvectors, with [Z.to_N] at the width index. *)
Definition to_sail_word {n : Z} (w : bv (Z.to_N n)) : mword n := w.
Definition of_sail_word {n : Z} (w : mword n) : bv (Z.to_N n) := w.

Lemma of_to_sail_word n (w : bv (Z.to_N n)) :
  of_sail_word (@to_sail_word n w) = w.
Proof. reflexivity. Qed.

Lemma to_of_sail_word n (w : mword n) :
  @to_sail_word n (of_sail_word w) = w.
Proof. reflexivity. Qed.

(* Only expose the instance when selected explicitly. In particular, do not
   change which FloatOps is inferred by downstream production proofs. *)
Definition SailFloatOps : FloatOps :=
  {| fp_f32_add rm := Sail.riscv_f32Add (rm_to_bv rm);
     fp_f32_sub rm := Sail.riscv_f32Sub (rm_to_bv rm);
     fp_f32_mul rm := Sail.riscv_f32Mul (rm_to_bv rm);
     fp_f32_div rm := Sail.riscv_f32Div (rm_to_bv rm);
     fp_f32_muladd rm := Sail.riscv_f32MulAdd (rm_to_bv rm);
     fp_f32_sqrt rm := Sail.riscv_f32Sqrt (rm_to_bv rm);
     fp_f64_add rm := Sail.riscv_f64Add (rm_to_bv rm);
     fp_f64_sub rm := Sail.riscv_f64Sub (rm_to_bv rm);
     fp_f64_mul rm := Sail.riscv_f64Mul (rm_to_bv rm);
     fp_f64_div rm := Sail.riscv_f64Div (rm_to_bv rm);
     fp_f64_muladd rm := Sail.riscv_f64MulAdd (rm_to_bv rm);
     fp_f64_sqrt rm := Sail.riscv_f64Sqrt (rm_to_bv rm);
     fp_f32_eq := Sail.riscv_f32Eq;
     fp_f32_lt := Sail.riscv_f32Lt;
     fp_f32_le := Sail.riscv_f32Le;
     fp_f32_lt_quiet := Sail.riscv_f32Lt_quiet;
     fp_f64_eq := Sail.riscv_f64Eq;
     fp_f64_lt := Sail.riscv_f64Lt;
     fp_f64_le := Sail.riscv_f64Le;
     fp_f64_lt_quiet := Sail.riscv_f64Lt_quiet;
     fp_f32_to_f64 rm := Sail.riscv_f32ToF64 (rm_to_bv rm);
     fp_f64_to_f32 rm := Sail.riscv_f64ToF32 (rm_to_bv rm);
     fp_f32_to_i32 rm := Sail.riscv_f32ToI32 (rm_to_bv rm);
     fp_f32_to_u32 rm := Sail.riscv_f32ToUi32 (rm_to_bv rm);
     fp_f32_to_i64 rm := Sail.riscv_f32ToI64 (rm_to_bv rm);
     fp_f32_to_u64 rm := Sail.riscv_f32ToUi64 (rm_to_bv rm);
     fp_f64_to_i32 rm := Sail.riscv_f64ToI32 (rm_to_bv rm);
     fp_f64_to_u32 rm := Sail.riscv_f64ToUi32 (rm_to_bv rm);
     fp_f64_to_i64 rm := Sail.riscv_f64ToI64 (rm_to_bv rm);
     fp_f64_to_u64 rm := Sail.riscv_f64ToUi64 (rm_to_bv rm);
     fp_i32_to_f32 rm := Sail.riscv_i32ToF32 (rm_to_bv rm);
     fp_u32_to_f32 rm := Sail.riscv_ui32ToF32 (rm_to_bv rm);
     fp_i64_to_f32 rm := Sail.riscv_i64ToF32 (rm_to_bv rm);
     fp_u64_to_f32 rm := Sail.riscv_ui64ToF32 (rm_to_bv rm);
     fp_i32_to_f64 rm := Sail.riscv_i32ToF64 (rm_to_bv rm);
     fp_u32_to_f64 rm := Sail.riscv_ui32ToF64 (rm_to_bv rm);
     fp_i64_to_f64 rm := Sail.riscv_i64ToF64 (rm_to_bv rm);
     fp_u64_to_f64 rm := Sail.riscv_ui64ToF64 (rm_to_bv rm) |}.

Lemma register_lookup_set_same r v s :
  ST.register_lookup r (ST.register_set r v s) = v.
Proof. apply ST.register_lookup_set. Qed.

Lemma register_lookup_set_other r q v s :
  ST.register_beq q r = false ->
  ST.register_lookup q (ST.register_set r v s) = ST.register_lookup q s.
Proof. apply ST.irrelevant_register_set. Qed.

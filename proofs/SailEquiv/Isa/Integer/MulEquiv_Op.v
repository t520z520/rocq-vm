From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions bitvector.tactics.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge SailWordOps
  ExecEquiv_Op.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Arithmetic lemmas for the high/low halves of a 128-bit product.    *)
(* ------------------------------------------------------------------ *)

Local Lemma mul_pow128_split : 2^128 = 2^64 * 2^64.
Proof.
  change (2^128) with (2^(64+64)).
  rewrite Z.pow_add_r by lia. reflexivity.
Qed.

Local Lemma mul_decomp z : z = (z / 2^128) * 2^128 + z mod 2^128.
Proof.
  set (q := z / 2^128). set (r := z mod 2^128).
  assert (H : z = 2^128 * (z / 2^128) + z mod 2^128)
    by (apply Z.div_mod; lia).
  symmetry. transitivity (2^128 * (z / 2^128) + z mod 2^128).
  - rewrite Z.mul_comm. reflexivity.
  - exact (eq_sym H).
Qed.

Local Lemma mul_mod_pow2_nested z :
  (z mod 2^128) mod 2^64 = z mod 2^64.
Proof.
  set (q := z / 2^128). set (r := z mod 2^128).
  assert (Hz : z = q * 2^128 + r) by (unfold q, r; apply mul_decomp).
  rewrite Hz.
  replace (q * 2^128) with (q * 2^64 * 2^64)
    by (rewrite mul_pow128_split; ring).
  replace (q * 2^64 * 2^64 + r) with (r + q * 2^64 * 2^64) by ring.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Local Lemma mul_div_mod_pow2_nested z :
  ((z mod 2^128) / 2^64) mod 2^64 = (z / 2^64) mod 2^64.
Proof.
  set (q := z / 2^128). set (r := z mod 2^128).
  assert (Hz : z = q * 2^128 + r) by (unfold q, r; apply mul_decomp).
  rewrite Hz.
  replace (q * 2^128) with (q * 2^64 * 2^64)
    by (rewrite mul_pow128_split; ring).
  replace (q * 2^64 * 2^64 + r) with (r + q * 2^64 * 2^64) by ring.
  rewrite Z.div_add by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Local Lemma mul_extract_self128 (x : bv 128) : bv_extract 0 128 x = x.
Proof.
  apply bv_eq. rewrite bv_extract_0_unsigned.
  apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma mul_slice_full128 (v : mword 128) :
  subrange_vec_dec v 127 0 = v.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx, MachineWord.slice.
  rewrite MachineWord.cast_idx_refl. apply mul_extract_self128.
Qed.

Lemma mul_to_bits_truncate128 z :
  Sail.to_bits_truncate 128 z = Z_to_bv 128 z.
Proof.
  unfold Sail.to_bits_truncate, get_slice_int, get_slice_int'.
  destruct z; try reflexivity; cbn -[mword_of_int];
    rewrite mul_slice_full128, autocast_refl;
    unfold mword_of_int, MachineWord.Z_to_word, MachineWord.Z_idx; reflexivity.
Qed.

Local Ltac mul_solve_slice :=
  unfold subrange_vec_dec; rewrite autocast_refl; unfold to_word_idx;
  rewrite MachineWord.cast_idx_refl; reflexivity.

Local Lemma mul_slice_low64 (x : mword 128) :
  subrange_vec_dec x 63 0 = bv_extract 0 64 x.
Proof. mul_solve_slice. Qed.

Local Lemma mul_slice_high64 (x : mword 128) :
  subrange_vec_dec x 127 64 = bv_extract 64 64 x.
Proof. mul_solve_slice. Qed.

Local Lemma mul_extract_low128 z :
  bv_extract 0 64 (Z_to_bv 128 z) = Z_to_bv 64 z.
Proof.
  apply bv_eq. rewrite bv_extract_0_unsigned, !Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus.
  change (Z.of_N 128) with (128%Z). change (Z.of_N 64) with (64%Z).
  rewrite mul_mod_pow2_nested. reflexivity.
Qed.

Local Lemma mul_extract_high128 z :
  bv_extract 64 64 (Z_to_bv 128 z) = Z_to_bv 64 (Z.shiftr z 64).
Proof.
  apply bv_eq. rewrite bv_extract_unsigned, !Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus.
  change (Z.of_N 128) with (128%Z). change (Z.of_N 64) with (64%Z).
  rewrite !Z.shiftr_div_pow2 by lia.
  rewrite mul_div_mod_pow2_nested. reflexivity.
Qed.

Local Lemma mul_sint_bv_signed n (x : mword n) : @sint n x = bv_signed x.
Proof. reflexivity. Qed.

Local Lemma mul_uint_bv_unsigned n (x : mword n) : @uint n x = bv_unsigned x.
Proof.
  unfold uint, MachineWord.word_to_N.
  rewrite Z2N.id; [reflexivity|apply bv_unsigned_in_range].
Qed.

(* The low half of the signed 128-bit product coincides with the VM's
   unsigned 64-bit multiplication. *)
Lemma mul_Z_to_bv_mul_signed (n : N) (x y : bv n) :
  Z_to_bv n (bv_signed x * bv_signed y) = bv_mul x y.
Proof.
  apply bv_eq. rewrite Z_to_bv_unsigned, bv_mul_unsigned.
  bv_wrap_simplify_solve.
Qed.

Lemma mul_low_value (x y : word64) :
  Sail.mult_to_bits_half 64 ST.Signed ST.Signed x y ST.Low =
    eval_muldiv64 MdMUL x y.
Proof.
  unfold Sail.mult_to_bits_half, eval_muldiv64.
  rewrite mul_to_bits_truncate128, mul_slice_low64, mul_extract_low128.
  rewrite !mul_sint_bv_signed, autocast_refl.
  apply mul_Z_to_bv_mul_signed.
Qed.

Lemma mulh_value (x y : word64) :
  Sail.mult_to_bits_half 64 ST.Signed ST.Signed x y ST.High =
    eval_muldiv64 MdMULH x y.
Proof.
  unfold Sail.mult_to_bits_half, eval_muldiv64.
  rewrite mul_to_bits_truncate128, mul_slice_high64, mul_extract_high128.
  rewrite !mul_sint_bv_signed, autocast_refl. reflexivity.
Qed.

Lemma mulhsu_value (x y : word64) :
  Sail.mult_to_bits_half 64 ST.Signed ST.Unsigned x y ST.High =
    eval_muldiv64 MdMULHSU x y.
Proof.
  unfold Sail.mult_to_bits_half, eval_muldiv64.
  rewrite mul_to_bits_truncate128, mul_slice_high64, mul_extract_high128.
  rewrite !mul_sint_bv_signed, !mul_uint_bv_unsigned, autocast_refl. reflexivity.
Qed.

Lemma mulhu_value (x y : word64) :
  Sail.mult_to_bits_half 64 ST.Unsigned ST.Unsigned x y ST.High =
    eval_muldiv64 MdMULHU x y.
Proof.
  unfold Sail.mult_to_bits_half, eval_muldiv64.
  rewrite mul_to_bits_truncate128, mul_slice_high64, mul_extract_high128.
  rewrite !mul_uint_bv_unsigned, autocast_refl. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* MUL / MULH / MULHSU / MULHU execution bridge.                      *)
(* ------------------------------------------------------------------ *)

(* The four legal `mul_op` shapes, plus an explicit failure for all
   remaining (architecturally unreachable) shapes. *)
Definition vm_mulop (m : ST.mul_op) : option MulDivOp :=
  match m.(ST.mul_op_result_part), m.(ST.mul_op_signed_rs1), m.(ST.mul_op_signed_rs2) with
  | ST.Low, ST.Signed, ST.Signed => Some MdMUL
  | ST.High, ST.Signed, ST.Signed => Some MdMULH
  | ST.High, ST.Signed, ST.Unsigned => Some MdMULHSU
  | ST.High, ST.Unsigned, ST.Unsigned => Some MdMULHU
  | _, _, _ => None
  end.

Definition eval_sail_mul (m : ST.mul_op) (x y : word64) : word64 :=
  Sail.mult_to_bits_half 64 m.(ST.mul_op_signed_rs1) m.(ST.mul_op_signed_rs2)
    x y m.(ST.mul_op_result_part).

Lemma eval_mulop_agreement (m : ST.mul_op) op (x y : word64) :
  vm_mulop m = Some op ->
  eval_sail_mul m x y = eval_muldiv64 op x y.
Proof.
  intros H.
  unfold eval_sail_mul.
  destruct m as [part s1 s2].
  destruct part; destruct s1; destruct s2; cbn [vm_mulop] in H.
  all: try discriminate H.
  all: inversion H; subst.
  all: cbn [ST.mul_op_result_part ST.mul_op_signed_rs1 ST.mul_op_signed_rs2].
  - apply mulh_value.
  - apply mulhsu_value.
  - apply mulhu_value.
  - apply mul_low_value.
Qed.

Lemma sail_mul_shape rs1 rs2 rd m :
  Sail.execute_MUL (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) m =
    sail_xbinary rs1 rs2 rd (eval_sail_mul m).
Proof.
  unfold Sail.execute_MUL, eval_sail_mul, sail_xbinary, Sail.xlen.
  reflexivity.
Qed.

(* Symbolic execution of the actual Sail MUL body for arbitrary operand
   and destination registers, including x0 and rd = rs1/rs2. *)
Theorem execute_mul_agrees fallback h s rs1 rs2 rd m op :
  R_xregs h s ->
  vm_mulop m = Some op ->
  let v := eval_muldiv64 op (read_xreg h rs1) (read_xreg h rs2) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_MUL (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) m)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR Hm v. rewrite sail_mul_shape. unfold v.
  rewrite <- (eval_mulop_agreement m op (read_xreg h rs1) (read_xreg h rs2) Hm).
  apply sail_xbinary_agrees. exact HR.
Qed.

(* ------------------------------------------------------------------ *)
(* MULW execution bridge (RV64 M).                                    *)
(* ------------------------------------------------------------------ *)

Local Lemma mul_extract_self32 (x : bv 32) : bv_extract 0 32 x = x.
Proof.
  apply bv_eq. rewrite bv_extract_0_unsigned.
  apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma mul_slice_full32 (v : mword 32) :
  subrange_vec_dec v 31 0 = v.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx, MachineWord.slice.
  rewrite MachineWord.cast_idx_refl. apply mul_extract_self32.
Qed.

Lemma mul_to_bits_truncate32 z :
  Sail.to_bits_truncate 32 z = Z_to_bv 32 z.
Proof.
  unfold Sail.to_bits_truncate, get_slice_int, get_slice_int'.
  destruct z; try reflexivity; cbn -[mword_of_int];
    rewrite mul_slice_full32, autocast_refl;
    unfold mword_of_int, MachineWord.Z_to_word, MachineWord.Z_idx; reflexivity.
Qed.

Definition eval_sail_mulw (x y : word64) : word64 :=
  @Sail.sign_extend' 32 64
    (Sail.to_bits_truncate 32
      (@sint 32 (@subrange_vec_dec 64 x 31 0) *
       @sint 32 (@subrange_vec_dec 64 y 31 0))).

Lemma eval_sail_mulw_value (x y : word64) :
  eval_sail_mulw x y = eval_muldiv32 Md32MUL x y.
Proof.
  unfold eval_sail_mulw, eval_muldiv32.
  rewrite (sail_low32 64 x), (sail_low32 64 y), mul_to_bits_truncate32.
  rewrite !mul_sint_bv_signed.
  apply f_equal.
  apply (mul_Z_to_bv_mul_signed 32%N).
Qed.

Lemma sail_mulw_shape rs1 rs2 rd :
  Sail.execute_MULW (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) =
    sail_xbinary rs1 rs2 rd eval_sail_mulw.
Proof.
  unfold Sail.execute_MULW, eval_sail_mulw, sail_xbinary.
  reflexivity.
Qed.

Theorem execute_mulw_agrees fallback h s rs1 rs2 rd :
  R_xregs h s ->
  let v := eval_muldiv32 Md32MUL (read_xreg h rs1) (read_xreg h rs2) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_MULW (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v. rewrite sail_mulw_shape. unfold v.
  rewrite <- eval_sail_mulw_value.
  apply sail_xbinary_agrees. exact HR.
Qed.

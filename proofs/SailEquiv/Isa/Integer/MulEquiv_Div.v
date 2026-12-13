From Stdlib Require Import ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Pure DIV/DIVU/REM/REMU agreement.                                  *)
(* ------------------------------------------------------------------ *)

Local Lemma div_extract_self64 (x : bv 64) : bv_extract 0 64 x = x.
Proof.
  apply bv_eq. rewrite bv_extract_0_unsigned.
  apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma div_slice_full64 (v : mword 64) :
  subrange_vec_dec v 63 0 = v.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx, MachineWord.slice.
  rewrite MachineWord.cast_idx_refl. apply div_extract_self64.
Qed.

Lemma div_to_bits_truncate64 z :
  Sail.to_bits_truncate 64 z = Z_to_bv 64 z.
Proof.
  unfold Sail.to_bits_truncate, get_slice_int, get_slice_int'.
  destruct z; try reflexivity; cbn -[mword_of_int];
    rewrite div_slice_full64, autocast_refl;
    unfold mword_of_int, MachineWord.Z_to_word, MachineWord.Z_idx; reflexivity.
Qed.

Local Lemma div_sint_bv_signed n (x : mword n) : @sint n x = bv_signed x.
Proof. reflexivity. Qed.

Local Lemma div_uint_bv_unsigned n (x : mword n) : @uint n x = bv_unsigned x.
Proof.
  unfold uint, MachineWord.word_to_N.
  rewrite Z2N.id; [reflexivity|apply bv_unsigned_in_range].
Qed.

Local Lemma div_Z_to_bv_bv_signed n (x : bv n) :
  Z_to_bv n (bv_signed x) = x.
Proof.
  apply bv_eq_signed. rewrite Z_to_bv_signed, bv_swrap_bv_signed. reflexivity.
Qed.

Local Lemma div_Z_to_bv_bv_unsigned n (x : bv n) :
  Z_to_bv n (bv_unsigned x) = x.
Proof. apply Z_to_bv_bv_unsigned. Qed.

Local Lemma div_zeqb_decide a b :
  (a =? b) = bool_decide (a = b).
Proof.
  destruct (a =? b) eqn:H.
  - apply Z.eqb_eq in H. subst b. symmetry. apply bool_decide_true. reflexivity.
  - apply Z.eqb_neq in H. symmetry. apply bool_decide_false. exact H.
Qed.

Local Lemma div_geb_decide a b :
  (a >=? b) = bool_decide (a >= b).
Proof.
  destruct (a >=? b) eqn:H.
  - apply Z.geb_le in H. rewrite bool_decide_true by lia. reflexivity.
  - rewrite Z.geb_leb in H. apply Z.leb_gt in H.
    rewrite bool_decide_false by lia. reflexivity.
Qed.

Local Lemma div_signed_range64 (x : bv 64) :
  - (2^63) <= bv_signed x < 2^63.
Proof.
  pose proof (bv_signed_in_range 64 x ltac:(lia)) as H.
  change (bv_half_modulus 64) with (2^63) in H.
  exact H.
Qed.

(* The only positive overflow of signed 64-bit truncating division is
   INT64_MIN / -1. *)
Local Lemma div_quot_overflow_iff a b :
  - (2^63) <= a < 2^63 ->
  - (2^63) <= b < 2^63 ->
  b <> 0 ->
  (Z.quot a b >= 2^63) <-> (a = - (2^63) /\ b = -1).
Proof.
  intros Ha Hb Hb0. split.
  - intro Hq.
    destruct (Z.lt_ge_cases 0 b) as [Hbp|Hbn].
    + exfalso.
      assert (Hupper : Z.quot a b <= 2^63 - 1).
      { apply Z.quot_le_upper_bound; [lia|]. nia. }
      lia.
    + assert (Hbn' : b < 0) by lia.
      assert (Hb1 : b = -1).
      { destruct (Z.eq_dec b (-1)) as [->|Hne]; [reflexivity|].
        exfalso.
        assert (Hb2 : b <= -2) by lia.
        set (c := - b). set (d := - a).
        assert (Hc : 0 < c) by (subst c; lia).
        assert (Hq' : Z.quot d c >= 2^63).
        { subst d c.
          replace (Z.quot (- a) (- b)) with (Z.quot a b)
            by (symmetry; apply Z.quot_opp_opp; lia).
          exact Hq. }
        destruct (Z.le_gt_cases d 0) as [Hd|Hd].
        * assert (Hle : Z.quot d c <= 0).
          { apply Z.quot_le_upper_bound; [exact Hc|].
            rewrite Z.mul_0_r. exact Hd. }
          lia.
        * assert (Hd0 : 0 <= d) by lia.
          assert (Hlt : Z.quot d c < 2^63).
          { apply Z.quot_lt_upper_bound; [exact Hd0|exact Hc|].
            subst d. assert (2^63 <= c * 2^63) by nia. lia. }
          lia. }
      subst b.
      assert (Hq' : Z.quot a (-1) = - a).
      { replace (Z.quot a (-1)) with (- (Z.quot a 1)).
        - rewrite Z.quot_1_r. reflexivity.
        - symmetry. apply (Z.quot_opp_r a 1). lia. }
      rewrite Hq' in Hq. lia.
  - intros [-> ->].
    assert (H : Z.quot (- (2^63)) (-1) = 2^63) by (vm_compute; reflexivity).
    rewrite H. lia.
Qed.

Definition vm_divop (is_unsigned : bool) : MulDivOp :=
  if is_unsigned then MdDIVU else MdDIV.

Definition vm_remop (is_unsigned : bool) : MulDivOp :=
  if is_unsigned then MdREMU else MdREM.

Definition eval_sail_div (is_unsigned : bool) (x y : word64) : word64 :=
  let a := if is_unsigned then @uint 64 x else @sint 64 x in
  let b := if is_unsigned then @uint 64 y else @sint 64 y in
  let q := if Z.eqb b 0 then Z.opp 1 else Z.quot a b in
  let q := if andb (negb is_unsigned) (Z.geb q (2^63))
           then Z.opp (2^63) else q in
  Sail.to_bits_truncate 64 q.

Definition eval_sail_rem (is_unsigned : bool) (x y : word64) : word64 :=
  let a := if is_unsigned then @uint 64 x else @sint 64 x in
  let b := if is_unsigned then @uint 64 y else @sint 64 y in
  let r := if Z.eqb b 0 then a else Z.rem a b in
  Sail.to_bits_truncate 64 r.

Lemma eval_sail_div_agreement is_unsigned x y :
  eval_sail_div is_unsigned x y =
  eval_muldiv64 (vm_divop is_unsigned) x y.
Proof.
  destruct is_unsigned.
  - (* DIVU *)
    unfold eval_sail_div, vm_divop, eval_muldiv64, riscv_div_unsigned.
    rewrite !div_uint_bv_unsigned.
    rewrite <- div_zeqb_decide.
    destruct (Z.eqb (bv_unsigned y) 0) eqn:Hb.
    + cbn. rewrite Hb. rewrite div_to_bits_truncate64. reflexivity.
    + cbn. rewrite Hb. rewrite div_to_bits_truncate64.
      rewrite Z.quot_div_nonneg.
      * reflexivity.
      * apply bv_unsigned_in_range.
      * apply Z.eqb_neq in Hb.
        destruct (bv_unsigned_in_range 64 y). lia.
  - (* DIV *)
    unfold eval_sail_div, vm_divop, eval_muldiv64, riscv_div_signed.
    rewrite !div_sint_bv_signed.
    rewrite <- div_zeqb_decide.
    destruct (Z.eqb (bv_signed y) 0) eqn:Hb.
    + cbn. rewrite Hb. rewrite div_to_bits_truncate64. reflexivity.
    + cbn. rewrite Hb.
      assert (Hb0 : bv_signed y <> 0) by
        (apply Z.eqb_neq in Hb; exact Hb).
      assert (Hmin : - (2^63) = - (2 ^ (Z.of_N 64 - 1))).
      { change (Z.of_N 64) with (64%Z). reflexivity. }
      rewrite Hmin.
      replace (2 ^ (64 - 1)) with (2 ^ 63) by reflexivity.
      rewrite div_geb_decide.
      rewrite (bool_decide_ext
        (Z.quot (bv_signed x) (bv_signed y) >= 2^63)
        (bv_signed x = - (2^63) /\ bv_signed y = -1)
        (div_quot_overflow_iff (bv_signed x) (bv_signed y)
          (div_signed_range64 x) (div_signed_range64 y) Hb0)).
      destruct (bool_decide
        (bv_signed x = - (2^63) /\ bv_signed y = -1)) eqn:Hov.
      * rewrite div_to_bits_truncate64.
        change (Z.of_N 64) with (64%Z).
        change (2 ^ (64 - 1)) with (2 ^ 63).
        reflexivity.
      * rewrite div_to_bits_truncate64. reflexivity.
Qed.

Lemma eval_sail_rem_agreement is_unsigned x y :
  eval_sail_rem is_unsigned x y =
  eval_muldiv64 (vm_remop is_unsigned) x y.
Proof.
  destruct is_unsigned.
  - (* REMU *)
    unfold eval_sail_rem, vm_remop, eval_muldiv64, riscv_rem_unsigned.
    rewrite !div_uint_bv_unsigned.
    rewrite <- div_zeqb_decide.
    destruct (Z.eqb (bv_unsigned y) 0) eqn:Hb.
    + cbn. rewrite Hb. rewrite div_to_bits_truncate64.
      apply div_Z_to_bv_bv_unsigned.
    + cbn. rewrite Hb. rewrite div_to_bits_truncate64.
      rewrite Z.rem_mod_nonneg.
      * reflexivity.
      * apply bv_unsigned_in_range.
      * apply Z.eqb_neq in Hb.
        destruct (bv_unsigned_in_range 64 y). lia.
  - (* REM *)
    unfold eval_sail_rem, vm_remop, eval_muldiv64, riscv_rem_signed.
    rewrite !div_sint_bv_signed.
    rewrite <- div_zeqb_decide.
    destruct (Z.eqb (bv_signed y) 0) eqn:Hb.
    + cbn. rewrite Hb. rewrite div_to_bits_truncate64.
      apply div_Z_to_bv_bv_signed.
    + cbn. rewrite Hb. rewrite div_to_bits_truncate64.
      destruct (bool_decide
        (bv_signed x = - (2 ^ (Z.of_N 64 - 1)) /\ bv_signed y = -1)) eqn:Hov.
      * apply bool_decide_eq_true_1 in Hov. destruct Hov as [Ha Hb1].
        rewrite Ha, Hb1.
        change (Z.of_N 64) with (64%Z).
        change (2 ^ (64 - 1)) with (2 ^ 63).
        replace (Z.rem (- (2^63)) (-1)) with (- Z.rem (2^63) 1).
        2: { symmetry. apply (Z.rem_opp_opp (2^63) 1). lia. }
        rewrite Z.rem_1_r. reflexivity.
      * change (bool_decide
          (bv_signed x = - 2 ^ (64 - 1) /\ bv_signed y = -1) = false) in Hov.
        rewrite Hov. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Symbolic execution bridges for the actual Sail bodies.             *)
(* ------------------------------------------------------------------ *)

Lemma sail_div_shape rs1 rs2 rd is_unsigned :
  Sail.execute_DIV (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) is_unsigned =
    sail_xbinary rs1 rs2 rd (eval_sail_div is_unsigned).
Proof.
  unfold Sail.execute_DIV, eval_sail_div, sail_xbinary, Sail.xlen, pow2,
    pow.
  reflexivity.
Qed.

Theorem execute_div_agrees fallback h s rs1 rs2 rd is_unsigned :
  R_xregs h s ->
  let v := eval_muldiv64 (vm_divop is_unsigned)
    (read_xreg h rs1) (read_xreg h rs2) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_DIV (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) is_unsigned)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v. rewrite sail_div_shape. unfold v.
  rewrite <- eval_sail_div_agreement.
  apply sail_xbinary_agrees. exact HR.
Qed.

Lemma sail_rem_shape rs1 rs2 rd is_unsigned :
  Sail.execute_REM (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) is_unsigned =
    sail_xbinary rs1 rs2 rd (eval_sail_rem is_unsigned).
Proof.
  unfold Sail.execute_REM, eval_sail_rem, sail_xbinary, Sail.xlen, pow2,
    pow.
  reflexivity.
Qed.

Theorem execute_rem_agrees fallback h s rs1 rs2 rd is_unsigned :
  R_xregs h s ->
  let v := eval_muldiv64 (vm_remop is_unsigned)
    (read_xreg h rs1) (read_xreg h rs2) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_REM (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) is_unsigned)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v. rewrite sail_rem_shape. unfold v.
  rewrite <- eval_sail_rem_agreement.
  apply sail_xbinary_agrees. exact HR.
Qed.

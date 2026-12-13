From Stdlib Require Import ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge SailWordOps.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* 32-bit arithmetic helpers, mirroring the 64-bit DIV/REM module.     *)
(* ------------------------------------------------------------------ *)

Local Lemma divw_extract_self32 (x : bv 32) : bv_extract 0 32 x = x.
Proof.
  apply bv_eq. rewrite bv_extract_0_unsigned.
  apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma divw_slice_full32 (v : mword 32) :
  subrange_vec_dec v 31 0 = v.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx, MachineWord.slice.
  rewrite MachineWord.cast_idx_refl. apply divw_extract_self32.
Qed.

Lemma divw_to_bits_truncate32 z :
  Sail.to_bits_truncate 32 z = Z_to_bv 32 z.
Proof.
  unfold Sail.to_bits_truncate, get_slice_int, get_slice_int'.
  destruct z; try reflexivity; cbn -[mword_of_int];
    rewrite divw_slice_full32, autocast_refl;
    unfold mword_of_int, MachineWord.Z_to_word, MachineWord.Z_idx; reflexivity.
Qed.

Local Lemma divw_sint_bv_signed n (x : mword n) : @sint n x = bv_signed x.
Proof. reflexivity. Qed.

Local Lemma divw_uint_bv_unsigned n (x : mword n) : @uint n x = bv_unsigned x.
Proof.
  unfold uint, MachineWord.word_to_N.
  rewrite Z2N.id; [reflexivity|apply bv_unsigned_in_range].
Qed.

Local Lemma divw_Z_to_bv_bv_signed n (x : bv n) :
  Z_to_bv n (bv_signed x) = x.
Proof.
  apply bv_eq_signed. rewrite Z_to_bv_signed, bv_swrap_bv_signed. reflexivity.
Qed.

Local Lemma divw_Z_to_bv_bv_unsigned n (x : bv n) :
  Z_to_bv n (bv_unsigned x) = x.
Proof. apply Z_to_bv_bv_unsigned. Qed.

Local Lemma divw_zeqb_decide a b :
  (a =? b) = bool_decide (a = b).
Proof.
  destruct (a =? b) eqn:H.
  - apply Z.eqb_eq in H. subst b. symmetry. apply bool_decide_true. reflexivity.
  - apply Z.eqb_neq in H. symmetry. apply bool_decide_false. exact H.
Qed.

Local Lemma divw_geb_decide a b :
  (a >=? b) = bool_decide (a >= b).
Proof.
  destruct (a >=? b) eqn:H.
  - apply Z.geb_le in H. rewrite bool_decide_true by lia. reflexivity.
  - rewrite Z.geb_leb in H. apply Z.leb_gt in H.
    rewrite bool_decide_false by lia. reflexivity.
Qed.

Local Lemma divw_signed_range32 (x : bv 32) :
  - (2^31) <= bv_signed x < 2^31.
Proof.
  pose proof (bv_signed_in_range 32 x ltac:(lia)) as H.
  change (bv_half_modulus 32) with (2^31) in H.
  exact H.
Qed.

(* The only positive overflow of signed 32-bit truncating division is
   INT32_MIN / -1. *)
Local Lemma divw_quot_overflow_iff a b :
  - (2^31) <= a < 2^31 ->
  - (2^31) <= b < 2^31 ->
  b <> 0 ->
  (Z.quot a b >= 2^31) <-> (a = - (2^31) /\ b = -1).
Proof.
  intros Ha Hb Hb0. split.
  - intro Hq.
    destruct (Z.lt_ge_cases 0 b) as [Hbp|Hbn].
    + exfalso.
      assert (Hupper : Z.quot a b <= 2^31 - 1).
      { apply Z.quot_le_upper_bound; [lia|]. nia. }
      lia.
    + assert (Hbn' : b < 0) by lia.
      assert (Hb1 : b = -1).
      { destruct (Z.eq_dec b (-1)) as [->|Hne]; [reflexivity|].
        exfalso.
        assert (Hb2 : b <= -2) by lia.
        set (c := - b). set (d := - a).
        assert (Hc : 0 < c) by (subst c; lia).
        assert (Hq' : Z.quot d c >= 2^31).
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
          assert (Hlt : Z.quot d c < 2^31).
          { apply Z.quot_lt_upper_bound; [exact Hd0|exact Hc|].
            subst d. assert (2^31 <= c * 2^31) by nia. lia. }
          lia. }
      subst b.
      assert (Hq' : Z.quot a (-1) = - a).
      { replace (Z.quot a (-1)) with (- (Z.quot a 1)).
        - rewrite Z.quot_1_r. reflexivity.
        - symmetry. apply (Z.quot_opp_r a 1). lia. }
      rewrite Hq' in Hq. lia.
  - intros [-> ->].
    assert (H : Z.quot (- (2^31)) (-1) = 2^31) by (vm_compute; reflexivity).
    rewrite H. lia.
Qed.

Definition vm_divwop (is_unsigned : bool) : MulDiv32Op :=
  if is_unsigned then Md32DIVU else Md32DIV.

Definition vm_remwop (is_unsigned : bool) : MulDiv32Op :=
  if is_unsigned then Md32REMU else Md32REM.

Definition eval_sail_divw (is_unsigned : bool) (x y : word64) : word64 :=
  let a32 := @subrange_vec_dec 64 x 31 0 in
  let b32 := @subrange_vec_dec 64 y 31 0 in
  let a := if is_unsigned then @uint 32 a32 else @sint 32 a32 in
  let b := if is_unsigned then @uint 32 b32 else @sint 32 b32 in
  let q := if Z.eqb b 0 then Z.opp 1 else Z.quot a b in
  let q := if andb (negb is_unsigned) (Z.geb q (2^31))
           then Z.opp (2^31) else q in
  @Sail.sign_extend' 32 64 (Sail.to_bits_truncate 32 q).

Definition eval_sail_remw (is_unsigned : bool) (x y : word64) : word64 :=
  let a32 := @subrange_vec_dec 64 x 31 0 in
  let b32 := @subrange_vec_dec 64 y 31 0 in
  let a := if is_unsigned then @uint 32 a32 else @sint 32 a32 in
  let b := if is_unsigned then @uint 32 b32 else @sint 32 b32 in
  let r := if Z.eqb b 0 then a else Z.rem a b in
  @Sail.sign_extend' 32 64 (Sail.to_bits_truncate 32 r).

Lemma eval_sail_divw_agreement is_unsigned x y :
  eval_sail_divw is_unsigned x y =
  eval_muldiv32 (vm_divwop is_unsigned) x y.
Proof.
  destruct is_unsigned.
  - (* DIVUW *)
    unfold eval_sail_divw, vm_divwop, eval_muldiv32, riscv_div_unsigned.
    rewrite (sail_low32 64 x), (sail_low32 64 y).
    rewrite !divw_uint_bv_unsigned.
    rewrite <- divw_zeqb_decide.
    destruct (Z.eqb (bv_unsigned (bv_extract 0 32 y)) 0) eqn:Hb.
    + cbn. rewrite Hb. rewrite divw_to_bits_truncate32. reflexivity.
    + cbn. rewrite Hb. rewrite divw_to_bits_truncate32.
      rewrite Z.quot_div_nonneg.
      * reflexivity.
      * apply bv_unsigned_in_range.
      * apply Z.eqb_neq in Hb.
        destruct (bv_unsigned_in_range 32 (bv_extract 0 32 y)). lia.
  - (* DIVW *)
    unfold eval_sail_divw, vm_divwop, eval_muldiv32, riscv_div_signed.
    rewrite (sail_low32 64 x), (sail_low32 64 y).
    rewrite !divw_sint_bv_signed.
    rewrite <- divw_zeqb_decide.
    destruct (Z.eqb (bv_signed (bv_extract 0 32 y)) 0) eqn:Hb.
    + cbn. rewrite Hb. rewrite divw_to_bits_truncate32. reflexivity.
    + cbn. rewrite Hb.
      assert (Hb0 : bv_signed (bv_extract 0 32 y) <> 0) by
        (apply Z.eqb_neq in Hb; exact Hb).
      assert (Hmin : - (2^31) = - (2 ^ (Z.of_N 32 - 1))).
      { change (Z.of_N 32) with (32%Z). reflexivity. }
      rewrite Hmin.
      replace (2 ^ (32 - 1)) with (2 ^ 31) by reflexivity.
      rewrite divw_geb_decide.
      rewrite (bool_decide_ext
        (Z.quot (bv_signed (bv_extract 0 32 x))
                (bv_signed (bv_extract 0 32 y)) >= 2^31)
        (bv_signed (bv_extract 0 32 x) = - (2^31) /\
         bv_signed (bv_extract 0 32 y) = -1)
        (divw_quot_overflow_iff
          (bv_signed (bv_extract 0 32 x))
          (bv_signed (bv_extract 0 32 y))
          (divw_signed_range32 (bv_extract 0 32 x))
          (divw_signed_range32 (bv_extract 0 32 y)) Hb0)).
      destruct (bool_decide
        (bv_signed (bv_extract 0 32 x) = - (2^31) /\
         bv_signed (bv_extract 0 32 y) = -1)) eqn:Hov.
      * rewrite divw_to_bits_truncate32.
        change (Z.of_N 32) with (32%Z).
        change (2 ^ (32 - 1)) with (2 ^ 31).
        reflexivity.
      * rewrite divw_to_bits_truncate32. reflexivity.
Qed.

Lemma eval_sail_remw_agreement is_unsigned x y :
  eval_sail_remw is_unsigned x y =
  eval_muldiv32 (vm_remwop is_unsigned) x y.
Proof.
  destruct is_unsigned.
  - (* REMUW *)
    unfold eval_sail_remw, vm_remwop, eval_muldiv32, riscv_rem_unsigned.
    rewrite (sail_low32 64 x), (sail_low32 64 y).
    rewrite !divw_uint_bv_unsigned.
    rewrite <- divw_zeqb_decide.
    destruct (Z.eqb (bv_unsigned (bv_extract 0 32 y)) 0) eqn:Hb.
    + cbn. rewrite Hb. rewrite divw_to_bits_truncate32.
      rewrite divw_Z_to_bv_bv_unsigned. reflexivity.
    + cbn. rewrite Hb. rewrite divw_to_bits_truncate32.
      rewrite Z.rem_mod_nonneg.
      * reflexivity.
      * apply bv_unsigned_in_range.
      * apply Z.eqb_neq in Hb.
        destruct (bv_unsigned_in_range 32 (bv_extract 0 32 y)). lia.
  - (* REMW *)
    unfold eval_sail_remw, vm_remwop, eval_muldiv32, riscv_rem_signed.
    rewrite (sail_low32 64 x), (sail_low32 64 y).
    rewrite !divw_sint_bv_signed.
    rewrite <- divw_zeqb_decide.
    destruct (Z.eqb (bv_signed (bv_extract 0 32 y)) 0) eqn:Hb.
    + cbn. rewrite Hb. rewrite divw_to_bits_truncate32.
      rewrite divw_Z_to_bv_bv_signed. reflexivity.
    + cbn. rewrite Hb. rewrite divw_to_bits_truncate32.
      destruct (bool_decide
        (bv_signed (bv_extract 0 32 x) = - (2 ^ (Z.of_N 32 - 1)) /\
         bv_signed (bv_extract 0 32 y) = -1)) eqn:Hov.
      * apply bool_decide_eq_true_1 in Hov. destruct Hov as [Ha Hb1].
        rewrite Ha, Hb1.
        change (Z.of_N 32) with (32%Z).
        change (2 ^ (32 - 1)) with (2 ^ 31).
        replace (Z.rem (- (2^31)) (-1)) with (- Z.rem (2^31) 1).
        2: { symmetry. apply (Z.rem_opp_opp (2^31) 1). lia. }
        rewrite Z.rem_1_r. reflexivity.
      * change (bool_decide
          (bv_signed (bv_extract 0 32 x) = - 2 ^ (32 - 1) /\
           bv_signed (bv_extract 0 32 y) = -1) = false) in Hov.
        rewrite Hov. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Symbolic execution bridges for the actual Sail bodies.             *)
(* ------------------------------------------------------------------ *)

Lemma sail_divw_shape rs1 rs2 rd is_unsigned :
  Sail.execute_DIVW (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) is_unsigned =
    sail_xbinary rs1 rs2 rd (eval_sail_divw is_unsigned).
Proof.
  unfold Sail.execute_DIVW, eval_sail_divw, sail_xbinary, Sail.xlen, pow2,
    pow.
  reflexivity.
Qed.

Theorem execute_divw_agrees fallback h s rs1 rs2 rd is_unsigned :
  R_xregs h s ->
  let v := eval_muldiv32 (vm_divwop is_unsigned)
    (read_xreg h rs1) (read_xreg h rs2) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_DIVW (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) is_unsigned)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v. rewrite sail_divw_shape. unfold v.
  rewrite <- eval_sail_divw_agreement.
  apply sail_xbinary_agrees. exact HR.
Qed.

Lemma sail_remw_shape rs1 rs2 rd is_unsigned :
  Sail.execute_REMW (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) is_unsigned =
    sail_xbinary rs1 rs2 rd (eval_sail_remw is_unsigned).
Proof.
  unfold Sail.execute_REMW, eval_sail_remw, sail_xbinary, Sail.xlen, pow2,
    pow.
  reflexivity.
Qed.

Theorem execute_remw_agrees fallback h s rs1 rs2 rd is_unsigned :
  R_xregs h s ->
  let v := eval_muldiv32 (vm_remwop is_unsigned)
    (read_xreg h rs1) (read_xreg h rs2) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_REMW (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) is_unsigned)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v. rewrite sail_remw_shape. unfold v.
  rewrite <- eval_sail_remw_agreement.
  apply sail_xbinary_agrees. exact HR.
Qed.

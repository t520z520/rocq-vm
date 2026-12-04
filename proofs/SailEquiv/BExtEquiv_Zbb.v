From Stdlib Require Import ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require riscv_extras sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge SailWordOps
  BExtEquiv_Op.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Open Scope Z_scope.

(* Execution-body slice for the remaining Zbb integer instructions.

   BExtEquiv_Op.v covers ANDN, ORN and XNOR.  This file adds the rest of
   the Zbb surface shared with RocqVM:

     register binary forms : MAX, MAXU, MIN, MINU, ROL, ROR
                            (Sail.execute_ZBB_RTYPE)
     word register forms  : ROLW, RORW       (Sail.execute_ZBB_RTYPEW)
     unary extension forms: SEXT.B, SEXT.H, ZEXT.H
                            (Sail.execute_ZBB_EXTOP)
     immediate rotate     : RORI, RORIW     (Sail.execute_RORI/RORIW)

   Each body is factored through the generic [sail_xbinary_agrees] or
   [sail_xunary_agrees] bridge in XRegBridge.v. *)

(* ------------------------------------------------------------------ *)
(* Basic conversions                                                  *)
(* ------------------------------------------------------------------ *)

Lemma sint_word64 (x : word64) : @sint 64 x = bv_signed x.
Proof. reflexivity. Qed.

Lemma uint_word64 (x : word64) : @uint 64 x = bv_unsigned x.
Proof.
  unfold uint, MachineWord.word_to_N.
  rewrite Z2N.id; [reflexivity|].
  apply bv_unsigned_in_range.
Qed.

Lemma uint_mword (n : Z) (x : mword n) : @uint n x = bv_unsigned x.
Proof.
  unfold uint, MachineWord.word_to_N.
  rewrite Z2N.id; [reflexivity|].
  apply bv_unsigned_in_range.
Qed.

Lemma sail_shiftl64 (x : word64) (k : Z) (Hk : 0 <= k) :
  @shiftl 64 x k = bv_shiftl x (Z_to_bv 64 k).
Proof.
  unfold shiftl, MachineWord.logical_shift_left, MachineWord.N_to_word,
    MachineWord.Z_idx.
  rewrite Z2N.id by exact Hk.
  reflexivity.
Qed.

Lemma sail_shiftr64 (x : word64) (k : Z) (Hk : 0 <= k) :
  @shiftr 64 x k = bv_shiftr x (Z_to_bv 64 k).
Proof.
  unfold shiftr, MachineWord.logical_shift_right, MachineWord.N_to_word,
    MachineWord.Z_idx.
  rewrite Z2N.id by exact Hk.
  reflexivity.
Qed.

Lemma sail_shiftl32 (x : word32) (k : Z) (Hk : 0 <= k) :
  @shiftl 32 x k = bv_shiftl x (Z_to_bv 32 k).
Proof.
  unfold shiftl, MachineWord.logical_shift_left, MachineWord.N_to_word,
    MachineWord.Z_idx.
  rewrite Z2N.id by exact Hk.
  reflexivity.
Qed.

Lemma sail_shiftr32 (x : word32) (k : Z) (Hk : 0 <= k) :
  @shiftr 32 x k = bv_shiftr x (Z_to_bv 32 k).
Proof.
  unfold shiftr, MachineWord.logical_shift_right, MachineWord.N_to_word,
    MachineWord.Z_idx.
  rewrite Z2N.id by exact Hk.
  reflexivity.
Qed.

Lemma bv_shiftl_zero64 (x : word64) :
  bv_shiftl x (Z_to_bv 64 0) = x.
Proof.
  apply bv_eq.
  rewrite bv_shiftl_unsigned, Z_to_bv_unsigned, bv_wrap_0,
    Z.shiftl_0_r, bv_wrap_bv_unsigned.
  reflexivity.
Qed.

Lemma Z_shiftr_high (x k n : Z) (Hk : 0 <= k)
    (Hx : 0 <= x < 2 ^ k) (Hkn : k <= n) :
  Z.shiftr x n = 0.
Proof.
  apply Z.bits_inj_0. intro m.
  destruct (Z_lt_ge_dec m 0) as [Hm | Hm].
  - rewrite Z.testbit_neg_r by lia. reflexivity.
  - rewrite Z.shiftr_spec by lia.
    assert (Hbit : Z.testbit x (m + n) = false).
    { exact (proj1 (Z.bounded_iff_bits_nonneg' k x ltac:(lia) ltac:(lia))
        Hx (m + n) ltac:(lia)). }
    rewrite Hbit. reflexivity.
Qed.

Lemma bv_shiftr_64_zero (x : word64) :
  bv_shiftr x (Z_to_bv 64 64) = bv_0 64.
Proof.
  apply bv_eq.
  rewrite bv_shiftr_unsigned, (Z_to_bv_small 64 64) by (change (0 <= 64 < 2 ^ 64); lia).
  rewrite bv_0_unsigned.
  apply Z_shiftr_high with (k := 64).
  - lia.
  - pose proof (bv_unsigned_in_range 64 x) as H.
    change (0 <= bv_unsigned x < 2 ^ 64) in H. exact H.
  - lia.
Qed.

Lemma bv_shiftr_32_zero (x : word32) :
  bv_shiftr x (Z_to_bv 32 32) = bv_0 32.
Proof.
  apply bv_eq.
  rewrite bv_shiftr_unsigned, (Z_to_bv_small 32 32) by (change (0 <= 32 < 2 ^ 32); lia).
  rewrite bv_0_unsigned.
  apply Z_shiftr_high with (k := 32).
  - lia.
  - pose proof (bv_unsigned_in_range 32 x) as H.
    change (0 <= bv_unsigned x < 2 ^ 32) in H. exact H.
  - lia.
Qed.

Lemma sail_rotatel64 (x : word64) (k : Z) (Hk : 0 <= k < 64) :
  @Sail.rotatel 64 x k =
    bv_or (bv_shiftl x (Z_to_bv 64 k))
      (bv_shiftr x (Z_to_bv 64 (64 - k))).
Proof.
  unfold Sail.rotatel.
  rewrite or_vec64.
  rewrite (sail_shiftl64 x k) by lia.
  rewrite (sail_shiftr64 x (64 - k)) by lia.
  reflexivity.
Qed.

Lemma sail_rotater64 (x : word64) (k : Z) (Hk : 0 <= k < 64) :
  @Sail.rotater 64 x k =
    bv_or (bv_shiftr x (Z_to_bv 64 k))
      (bv_shiftl x (Z_to_bv 64 (64 - k))).
Proof.
  unfold Sail.rotater.
  rewrite or_vec64.
  rewrite (sail_shiftr64 x k) by lia.
  rewrite (sail_shiftl64 x (64 - k)) by lia.
  reflexivity.
Qed.

Lemma sail_rotatel32 (x : word32) (k : Z) (Hk : 0 <= k < 32) :
  @Sail.rotatel 32 x k =
    bv_or (bv_shiftl x (Z_to_bv 32 k))
      (bv_shiftr x (Z_to_bv 32 (32 - k))).
Proof.
  unfold Sail.rotatel.
  rewrite (sail_shiftl32 x k) by lia.
  rewrite (sail_shiftr32 x (32 - k)) by lia.
  reflexivity.
Qed.

Lemma sail_rotater32 (x : word32) (k : Z) (Hk : 0 <= k < 32) :
  @Sail.rotater 32 x k =
    bv_or (bv_shiftr x (Z_to_bv 32 k))
      (bv_shiftl x (Z_to_bv 32 (32 - k))).
Proof.
  unfold Sail.rotater.
  rewrite (sail_shiftr32 x k) by lia.
  rewrite (sail_shiftl32 x (32 - k)) by lia.
  reflexivity.
Qed.

Lemma bv_shiftr_zero64 (x : word64) :
  bv_shiftr x (Z_to_bv 64 0) = x.
Proof.
  apply bv_eq.
  rewrite bv_shiftr_unsigned, Z_to_bv_unsigned, bv_wrap_0,
    Z.shiftr_0_r.
  reflexivity.
Qed.

Lemma bv_shiftr_zero32 (x : word32) :
  bv_shiftr x (Z_to_bv 32 0) = x.
Proof.
  apply bv_eq.
  rewrite bv_shiftr_unsigned, Z_to_bv_unsigned, bv_wrap_0,
    Z.shiftr_0_r.
  reflexivity.
Qed.

Lemma bv_shiftl_64_zero (x : word64) :
  bv_shiftl x (Z_to_bv 64 64) = bv_0 64.
Proof.
  apply bv_eq.
  rewrite bv_shiftl_unsigned, (Z_to_bv_small 64 64) by (change (0 <= 64 < 2 ^ 64); lia).
  rewrite bv_0_unsigned.
  apply Z.bits_inj_0. intro i.
  destruct (Z_lt_ge_dec i 0) as [Hi | Hi].
  - rewrite Z.testbit_neg_r by lia. reflexivity.
  - rewrite bv_wrap_spec by lia.
    cbn [Z.of_N].
    destruct (Z_lt_ge_dec i 64) as [Hi64 | Hi64].
    + rewrite (Z.shiftl_spec_low (bv_unsigned x) 64 i) by lia.
      rewrite andb_false_r. reflexivity.
    + assert (Hlt : bool_decide (i < 64) = false) by
        (apply bool_decide_eq_false_2; lia).
      rewrite Hlt. reflexivity.
Qed.

Lemma bv_shiftl_32_zero (x : word32) :
  bv_shiftl x (Z_to_bv 32 32) = bv_0 32.
Proof.
  apply bv_eq.
  rewrite bv_shiftl_unsigned, (Z_to_bv_small 32 32) by (change (0 <= 32 < 2 ^ 32); lia).
  rewrite bv_0_unsigned.
  apply Z.bits_inj_0. intro i.
  destruct (Z_lt_ge_dec i 0) as [Hi | Hi].
  - rewrite Z.testbit_neg_r by lia. reflexivity.
  - rewrite bv_wrap_spec by lia.
    cbn [Z.of_N].
    destruct (Z_lt_ge_dec i 32) as [Hi32 | Hi32].
    + rewrite (Z.shiftl_spec_low (bv_unsigned x) 32 i) by lia.
      rewrite andb_false_r. reflexivity.
    + assert (Hlt : bool_decide (i < 32) = false) by
        (apply bool_decide_eq_false_2; lia).
      rewrite Hlt. reflexivity.
Qed.

Lemma rol_or_expr (x : word64) (k : Z) (Hk : 0 <= k < 64) :
  (if Z.eqb k 0 then x
   else bv_or (bv_shiftl x (Z_to_bv 64 k))
          (bv_shiftr x (Z_to_bv 64 (64 - k)))) =
  bv_or (bv_shiftl x (Z_to_bv 64 k))
    (bv_shiftr x (Z_to_bv 64 (64 - k))).
Proof.
  destruct (Z.eqb k 0) eqn:Ek.
  - apply Z.eqb_eq in Ek. subst k.
    cbn [Z.sub].
    rewrite bv_shiftl_zero64, bv_shiftr_64_zero.
    symmetry. apply bv_or_0_r. rewrite bv_0_unsigned. reflexivity.
  - reflexivity.
Qed.

Lemma ror_or_expr (x : word64) (k : Z) (Hk : 0 <= k < 64) :
  (if Z.eqb k 0 then x
   else bv_or (bv_shiftr x (Z_to_bv 64 k))
          (bv_shiftl x (Z_to_bv 64 (64 - k)))) =
  bv_or (bv_shiftr x (Z_to_bv 64 k))
    (bv_shiftl x (Z_to_bv 64 (64 - k))).
Proof.
  destruct (Z.eqb k 0) eqn:Ek.
  - apply Z.eqb_eq in Ek. subst k.
    cbn [Z.sub].
    rewrite bv_shiftr_zero64, bv_shiftl_64_zero.
    symmetry. apply bv_or_0_r. rewrite bv_0_unsigned. reflexivity.
  - reflexivity.
Qed.

Lemma rolw_or_expr (x : word32) (k : Z) (Hk : 0 <= k < 32) :
  (if Z.eqb k 0 then x
   else bv_or (bv_shiftl x (Z_to_bv 32 k))
          (bv_shiftr x (Z_to_bv 32 (32 - k)))) =
  bv_or (bv_shiftl x (Z_to_bv 32 k))
    (bv_shiftr x (Z_to_bv 32 (32 - k))).
Proof.
  destruct (Z.eqb k 0) eqn:Ek.
  - apply Z.eqb_eq in Ek. subst k.
    cbn [Z.sub].
    assert (H : bv_shiftl x (Z_to_bv 32 0) = x) by
      (apply bv_eq; rewrite bv_shiftl_unsigned, Z_to_bv_unsigned, bv_wrap_0,
        Z.shiftl_0_r, bv_wrap_bv_unsigned; reflexivity).
    rewrite H, bv_shiftr_32_zero.
    symmetry. apply bv_or_0_r. rewrite bv_0_unsigned. reflexivity.
  - reflexivity.
Qed.

Lemma rorw_or_expr (x : word32) (k : Z) (Hk : 0 <= k < 32) :
  (if Z.eqb k 0 then x
   else bv_or (bv_shiftr x (Z_to_bv 32 k))
          (bv_shiftl x (Z_to_bv 32 (32 - k)))) =
  bv_or (bv_shiftr x (Z_to_bv 32 k))
    (bv_shiftl x (Z_to_bv 32 (32 - k))).
Proof.
  destruct (Z.eqb k 0) eqn:Ek.
  - apply Z.eqb_eq in Ek. subst k.
    cbn [Z.sub].
    rewrite bv_shiftr_zero32, bv_shiftl_32_zero.
    symmetry. apply bv_or_0_r. rewrite bv_0_unsigned. reflexivity.
  - reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Register binary forms: MAX / MAXU / MIN / MINU / ROL / ROR        *)
(* ------------------------------------------------------------------ *)

Lemma sail_max_eq (x y : word64) :
  (if @Sail.zopz0zK_s 64 x y then x else y) =
  (if bool_decide (bv_signed x >= bv_signed y) then x else y).
Proof.
  unfold Sail.zopz0zK_s.
  change ((if Z.gtb (bv_signed x) (bv_signed y) then x else y) =
    (if bool_decide (bv_signed x >= bv_signed y) then x else y)).
  destruct (Z.lt_trichotomy (bv_signed x) (bv_signed y))
    as [Hlt | [Heq | Hgt]].
  - assert (Hg : Z.gtb (bv_signed x) (bv_signed y) = false).
    { rewrite Z.gtb_ltb. apply Z.ltb_nlt. lia. }
    assert (Hb : bool_decide (bv_signed x >= bv_signed y) = false).
    { apply bool_decide_eq_false_2. lia. }
    now rewrite Hg, Hb.
  - apply bv_eq_signed in Heq. subst y.
    assert (Hg : Z.gtb (bv_signed x) (bv_signed x) = false).
    { rewrite Z.gtb_ltb, Z.ltb_irrefl. reflexivity. }
    assert (Hb : bool_decide (bv_signed x >= bv_signed x) = true).
    { apply bool_decide_eq_true_2. lia. }
    now rewrite Hg, Hb.
  - assert (Hg : Z.gtb (bv_signed x) (bv_signed y) = true).
    { apply Z.gtb_gt. lia. }
    assert (Hb : bool_decide (bv_signed x >= bv_signed y) = true).
    { apply bool_decide_eq_true_2. lia. }
    now rewrite Hg, Hb.
Qed.

Lemma Z_ltb_bool_decide (a b : Z) :
  (a <? b) = bool_decide (a < b).
Proof.
  destruct (a <? b) eqn:H.
  - apply Z.ltb_lt in H. symmetry. apply bool_decide_eq_true_2. exact H.
  - apply Z.ltb_nlt in H. symmetry. apply bool_decide_eq_false_2. exact H.
Qed.

Lemma sail_min_eq (x y : word64) :
  (if @Sail.zopz0zI_s 64 x y then x else y) =
  (if bool_decide (bv_signed x < bv_signed y) then x else y).
Proof.
  unfold Sail.zopz0zI_s.
  rewrite !sint_word64, Z_ltb_bool_decide.
  reflexivity.
Qed.

Lemma sail_maxu_eq (x y : word64) :
  (if @Sail.zopz0zK_u 64 x y then x else y) =
  (if bool_decide (bv_unsigned x >= bv_unsigned y) then x else y).
Proof.
  unfold Sail.zopz0zK_u.
  rewrite !uint_word64.
  destruct (Z.lt_trichotomy (bv_unsigned x) (bv_unsigned y))
    as [Hlt | [Heq | Hgt]].
  - assert (Hg : Z.gtb (bv_unsigned x) (bv_unsigned y) = false).
    { rewrite Z.gtb_ltb. apply Z.ltb_nlt. lia. }
    assert (Hb : bool_decide (bv_unsigned x >= bv_unsigned y) = false).
    { apply bool_decide_eq_false_2. lia. }
    now rewrite Hg, Hb.
  - apply bv_eq in Heq. subst y.
    assert (Hg : Z.gtb (bv_unsigned x) (bv_unsigned x) = false).
    { rewrite Z.gtb_ltb, Z.ltb_irrefl. reflexivity. }
    assert (Hb : bool_decide (bv_unsigned x >= bv_unsigned x) = true).
    { apply bool_decide_eq_true_2. lia. }
    now rewrite Hg, Hb.
  - assert (Hg : Z.gtb (bv_unsigned x) (bv_unsigned y) = true).
    { apply Z.gtb_gt. lia. }
    assert (Hb : bool_decide (bv_unsigned x >= bv_unsigned y) = true).
    { apply bool_decide_eq_true_2. lia. }
    now rewrite Hg, Hb.
Qed.

Lemma sail_minu_eq (x y : word64) :
  (if @Sail.zopz0zI_u 64 x y then x else y) =
  (if bool_decide (bv_unsigned x < bv_unsigned y) then x else y).
Proof.
  unfold Sail.zopz0zI_u.
  rewrite !uint_word64, Z_ltb_bool_decide.
  reflexivity.
Qed.

Lemma sail_rotate_left64 (x : word64) (s : mword 6) :
  @Sail.rotate_bits_left 64 6 x s =
    bv_or (bv_shiftl x (Z_to_bv 64 (bv_unsigned s)))
      (bv_shiftr x (Z_to_bv 64 (64 - bv_unsigned s))).
Proof.
  unfold Sail.rotate_bits_left.
  rewrite uint_mword.
  apply sail_rotatel64.
  pose proof (bv_unsigned_in_range 6 s) as H.
  change (0 <= bv_unsigned s < 2 ^ 6) in H. lia.
Qed.

Lemma sail_rotate_right64 (x : word64) (s : mword 6) :
  @Sail.rotate_bits_right 64 6 x s =
    bv_or (bv_shiftr x (Z_to_bv 64 (bv_unsigned s)))
      (bv_shiftl x (Z_to_bv 64 (64 - bv_unsigned s))).
Proof.
  unfold Sail.rotate_bits_right.
  rewrite uint_mword.
  apply sail_rotater64.
  pose proof (bv_unsigned_in_range 6 s) as H.
  change (0 <= bv_unsigned s < 2 ^ 6) in H. lia.
Qed.

Lemma eval_brop_zbb_max (x y : word64) :
  eval_sail_brop_zbb ST.MAX x y = eval_bitmanip_bin BmMAX x y.
Proof.
  cbn [eval_sail_brop_zbb eval_bitmanip_bin].
  now rewrite sail_max_eq.
Qed.

Lemma eval_brop_zbb_maxu (x y : word64) :
  eval_sail_brop_zbb ST.MAXU x y = eval_bitmanip_bin BmMAXU x y.
Proof.
  cbn [eval_sail_brop_zbb eval_bitmanip_bin].
  now rewrite sail_maxu_eq.
Qed.

Lemma eval_brop_zbb_min (x y : word64) :
  eval_sail_brop_zbb ST.MIN x y = eval_bitmanip_bin BmMIN x y.
Proof.
  cbn [eval_sail_brop_zbb eval_bitmanip_bin].
  now rewrite sail_min_eq.
Qed.

Lemma eval_brop_zbb_minu (x y : word64) :
  eval_sail_brop_zbb ST.MINU x y = eval_bitmanip_bin BmMINU x y.
Proof.
  cbn [eval_sail_brop_zbb eval_bitmanip_bin].
  now rewrite sail_minu_eq.
Qed.

Lemma sail_low6_log2 (y : word64) :
  @subrange_vec_dec 64 y (6 - 1) 0 = bv_extract 0 6 y.
Proof. apply sail_low6. Qed.

Lemma eval_brop_zbb_rol (x y : word64) :
  eval_sail_brop_zbb ST.ROL x y = eval_bitmanip_bin BmROL x y.
Proof.
  unfold eval_sail_brop_zbb, Sail.log2_xlen, Sail.xlen.
  cbn [eval_bitmanip_bin Z.sub].
  rewrite sail_low6_log2, sail_rotate_left64.
  rewrite rol_or_expr.
  - reflexivity.
  - pose proof (bv_unsigned_in_range 6 (bv_extract 0 6 y)) as H.
    change (0 <= bv_unsigned (bv_extract 0 6 y) < 2 ^ 6) in H. lia.
Qed.

Lemma eval_brop_zbb_ror (x y : word64) :
  eval_sail_brop_zbb ST.ROR x y = eval_bitmanip_bin BmROR x y.
Proof.
  unfold eval_sail_brop_zbb, Sail.log2_xlen, Sail.xlen.
  cbn [eval_bitmanip_bin Z.sub].
  rewrite sail_low6_log2, sail_rotate_right64.
  rewrite ror_or_expr.
  - reflexivity.
  - pose proof (bv_unsigned_in_range 6 (bv_extract 0 6 y)) as H.
    change (0 <= bv_unsigned (bv_extract 0 6 y) < 2 ^ 6) in H. lia.
Qed.

Definition vm_brop_zbb_all (b : ST.brop_zbb) (op : BitmanipBinOp) : Prop :=
  (b = ST.ANDN /\ op = BmANDN) \/
  (b = ST.ORN /\ op = BmORN) \/
  (b = ST.XNOR /\ op = BmXNOR) \/
  (b = ST.MAX /\ op = BmMAX) \/
  (b = ST.MAXU /\ op = BmMAXU) \/
  (b = ST.MIN /\ op = BmMIN) \/
  (b = ST.MINU /\ op = BmMINU) \/
  (b = ST.ROL /\ op = BmROL) \/
  (b = ST.ROR /\ op = BmROR).

Lemma eval_brop_zbb_all_agreement (b : ST.brop_zbb) (op : BitmanipBinOp)
    (x y : word64) :
  vm_brop_zbb_all b op ->
  eval_sail_brop_zbb b x y = eval_bitmanip_bin op x y.
Proof.
  intros H.
  unfold vm_brop_zbb_all in H.
  repeat match goal with
  | H : _ \/ _ |- _ => destruct H as [[-> ->] | H]
  | H : _ /\ _ |- _ => destruct H as [-> ->]
  end.
  all: first [ apply eval_brop_zbb_agreement; reflexivity
             | apply eval_brop_zbb_max
             | apply eval_brop_zbb_maxu
             | apply eval_brop_zbb_min
             | apply eval_brop_zbb_minu
             | apply eval_brop_zbb_rol
             | apply eval_brop_zbb_ror ].
Qed.

Theorem execute_zbb_rtype_all_agrees fallback h s rs1 rs2 rd b op :
  R_xregs h s ->
  vm_brop_zbb_all b op ->
  let v := eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_ZBB_RTYPE (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) b)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR Hb v. rewrite sail_zbb_rtype_shape. unfold v.
  rewrite <- (eval_brop_zbb_all_agreement b op
    (read_xreg h rs1) (read_xreg h rs2) Hb).
  apply sail_xbinary_agrees. exact HR.
Qed.

(* ------------------------------------------------------------------ *)
(* Word register forms: ROLW / RORW                                   *)
(* ------------------------------------------------------------------ *)

Definition eval_sail_bropw_zbb (op : ST.bropw_zbb) (x y : word64) : word64 :=
  let x32 := @subrange_vec_dec 64 x 31 0 in
  let sh := @subrange_vec_dec 64 y 4 0 in
  Sail.sign_extend' 64
    (match op with
     | ST.ROLW => @Sail.rotate_bits_left 32 5 x32 sh
     | ST.RORW => @Sail.rotate_bits_right 32 5 x32 sh
     end).

Definition vm_bropw_zbb (b : ST.bropw_zbb) (op : BitmanipBinOp) : Prop :=
  (b = ST.ROLW /\ op = BmROLW) \/ (b = ST.RORW /\ op = BmRORW).

Lemma sail_rotate_left32 (x : word32) (s : mword 5) :
  @Sail.rotate_bits_left 32 5 x s =
    bv_or (bv_shiftl x (Z_to_bv 32 (bv_unsigned s)))
      (bv_shiftr x (Z_to_bv 32 (32 - bv_unsigned s))).
Proof.
  unfold Sail.rotate_bits_left.
  rewrite uint_mword.
  apply sail_rotatel32.
  pose proof (bv_unsigned_in_range 5 s) as H.
  change (0 <= bv_unsigned s < 2 ^ 5) in H. lia.
Qed.

Lemma sail_rotate_right32 (x : word32) (s : mword 5) :
  @Sail.rotate_bits_right 32 5 x s =
    bv_or (bv_shiftr x (Z_to_bv 32 (bv_unsigned s)))
      (bv_shiftl x (Z_to_bv 32 (32 - bv_unsigned s))).
Proof.
  unfold Sail.rotate_bits_right.
  rewrite uint_mword.
  apply sail_rotater32.
  pose proof (bv_unsigned_in_range 5 s) as H.
  change (0 <= bv_unsigned s < 2 ^ 5) in H. lia.
Qed.

Lemma eval_bropw_zbb_rolw (x y : word64) :
  eval_sail_bropw_zbb ST.ROLW x y = eval_bitmanip_bin BmROLW x y.
Proof.
  unfold eval_sail_bropw_zbb.
  cbn [eval_bitmanip_bin].
  rewrite (sail_low32 64 x), (sail_low5 64 y).
  rewrite sail_rotate_left32.
  change (sext64
    (bv_or (bv_extract 0 32 x ≪ Z_to_bv 32 (bv_unsigned (bv_extract 0 5 y)))
       (bv_extract 0 32 x ≫ Z_to_bv 32 (32 - bv_unsigned (bv_extract 0 5 y)))) =
    sext64
      (if bv_unsigned (bv_extract 0 5 y) =? 0
       then bv_extract 0 32 x
       else bv_or (bv_extract 0 32 x ≪ Z_to_bv 32 (bv_unsigned (bv_extract 0 5 y)))
         (bv_extract 0 32 x ≫ Z_to_bv 32 (32 - bv_unsigned (bv_extract 0 5 y))))).
  apply f_equal.
  symmetry.
  apply (rolw_or_expr (bv_extract 0 32 x) (bv_unsigned (bv_extract 0 5 y))
    ltac:(pose proof (bv_unsigned_in_range 5 (bv_extract 0 5 y)) as H;
          change (0 <= bv_unsigned (bv_extract 0 5 y) < 2 ^ 5) in H; lia)).
Qed.

Lemma eval_bropw_zbb_rorw (x y : word64) :
  eval_sail_bropw_zbb ST.RORW x y = eval_bitmanip_bin BmRORW x y.
Proof.
  unfold eval_sail_bropw_zbb.
  cbn [eval_bitmanip_bin].
  rewrite (sail_low32 64 x), (sail_low5 64 y).
  rewrite sail_rotate_right32.
  change (sext64
    (bv_or (bv_extract 0 32 x ≫ Z_to_bv 32 (bv_unsigned (bv_extract 0 5 y)))
       (bv_extract 0 32 x ≪ Z_to_bv 32 (32 - bv_unsigned (bv_extract 0 5 y)))) =
    sext64
      (if bv_unsigned (bv_extract 0 5 y) =? 0
       then bv_extract 0 32 x
       else bv_or (bv_extract 0 32 x ≫ Z_to_bv 32 (bv_unsigned (bv_extract 0 5 y)))
         (bv_extract 0 32 x ≪ Z_to_bv 32 (32 - bv_unsigned (bv_extract 0 5 y))))).
  apply f_equal.
  symmetry.
  apply (rorw_or_expr (bv_extract 0 32 x) (bv_unsigned (bv_extract 0 5 y))
    ltac:(pose proof (bv_unsigned_in_range 5 (bv_extract 0 5 y)) as H;
          change (0 <= bv_unsigned (bv_extract 0 5 y) < 2 ^ 5) in H; lia)).
Qed.

Lemma sail_zbb_rtypew_shape (b : ST.bropw_zbb) rs1 rs2 rd :
  Sail.execute_ZBB_RTYPEW (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) b =
    sail_xbinary rs1 rs2 rd (eval_sail_bropw_zbb b).
Proof.
  unfold Sail.execute_ZBB_RTYPEW, eval_sail_bropw_zbb, sail_xbinary,
    ST.Defs.bind0.
  reflexivity.
Qed.

Lemma eval_bropw_zbb_agreement (b : ST.bropw_zbb) (op : BitmanipBinOp)
    (x y : word64) :
  vm_bropw_zbb b op ->
  eval_sail_bropw_zbb b x y = eval_bitmanip_bin op x y.
Proof.
  intros [[-> ->] | [-> ->]].
  - apply eval_bropw_zbb_rolw.
  - apply eval_bropw_zbb_rorw.
Qed.

Theorem execute_zbb_rtypew_agrees fallback h s rs1 rs2 rd b op :
  R_xregs h s ->
  vm_bropw_zbb b op ->
  let v := eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_ZBB_RTYPEW (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) b)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR Hb v. rewrite sail_zbb_rtypew_shape. unfold v.
  rewrite <- (eval_bropw_zbb_agreement b op
    (read_xreg h rs1) (read_xreg h rs2) Hb).
  apply sail_xbinary_agrees. exact HR.
Qed.

(* ------------------------------------------------------------------ *)
(* Unary extension forms: SEXT.B / SEXT.H / ZEXT.H                    *)
(* ------------------------------------------------------------------ *)

Definition eval_sail_extop_zbb (op : ST.extop_zbb) (x : word64) : word64 :=
  match op with
  | ST.SEXTB => Sail.sign_extend' 64 (@subrange_vec_dec 64 x 7 0)
  | ST.SEXTH => Sail.sign_extend' 64 (@subrange_vec_dec 64 x 15 0)
  | ST.ZEXTH => Sail.zero_extend' 64 (@subrange_vec_dec 64 x 15 0)
  end.

Definition vm_extop_zbb (b : ST.extop_zbb) (op : BitmanipUnOp) : Prop :=
  (b = ST.SEXTB /\ op = BmSEXTB) \/
  (b = ST.SEXTH /\ op = BmSEXTH) \/
  (b = ST.ZEXTH /\ op = BmZEXTH).

Lemma sail_low8 (n : Z) (x : mword n) :
  @subrange_vec_dec n x 7 0 = bv_extract 0 8 x.
Proof.
  unfold subrange_vec_dec, to_word_idx.
  rewrite autocast_refl.
  rewrite MachineWord.cast_idx_refl.
  reflexivity.
Qed.

Lemma sign_extend64_subrange8 (x : word64) :
  Sail.sign_extend' 64 (@subrange_vec_dec 64 x 7 0) =
    sext64 (bv_extract 0 8 x).
Proof.
  rewrite (sail_low8 64 x).
  unfold sext64. reflexivity.
Qed.

Lemma sail_low16 (n : Z) (x : mword n) :
  @subrange_vec_dec n x 15 0 = bv_extract 0 16 x.
Proof.
  unfold subrange_vec_dec, to_word_idx.
  rewrite autocast_refl.
  rewrite MachineWord.cast_idx_refl.
  reflexivity.
Qed.

Lemma sign_extend64_subrange16 (x : word64) :
  Sail.sign_extend' 64 (@subrange_vec_dec 64 x 15 0) =
    sext64 (bv_extract 0 16 x).
Proof.
  rewrite (sail_low16 64 x).
  unfold sext64. reflexivity.
Qed.

Lemma zero_extend64_subrange16 (x : word64) :
  Sail.zero_extend' 64 (@subrange_vec_dec 64 x 15 0) =
    zext64 (bv_extract 0 16 x).
Proof.
  rewrite (sail_low16 64 x).
  unfold zext64. reflexivity.
Qed.

Lemma eval_extop_zbb_agreement (b : ST.extop_zbb) (op : BitmanipUnOp)
    (x : word64) :
  vm_extop_zbb b op ->
  eval_sail_extop_zbb b x = eval_bitmanip_un op x.
Proof.
  intros H.
  destruct H as [[-> ->] | [[-> ->] | [-> ->]]].
  - cbn [eval_sail_extop_zbb eval_bitmanip_un].
    apply sign_extend64_subrange8.
  - cbn [eval_sail_extop_zbb eval_bitmanip_un].
    apply sign_extend64_subrange16.
  - cbn [eval_sail_extop_zbb eval_bitmanip_un].
    apply zero_extend64_subrange16.
Qed.

Lemma sail_zbb_extop_shape (b : ST.extop_zbb) rs1 rd :
  Sail.execute_ZBB_EXTOP (ST.Regidx rs1) (ST.Regidx rd) b =
    sail_xunary rs1 rd (eval_sail_extop_zbb b).
Proof.
  unfold Sail.execute_ZBB_EXTOP, eval_sail_extop_zbb, sail_xunary.
  reflexivity.
Qed.

Theorem execute_zbb_extop_agrees fallback h s rs1 rd b op :
  R_xregs h s ->
  vm_extop_zbb b op ->
  let v := eval_bitmanip_un op (read_xreg h rs1) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_ZBB_EXTOP (ST.Regidx rs1) (ST.Regidx rd) b)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR Hb v. rewrite sail_zbb_extop_shape. unfold v.
  rewrite <- (eval_extop_zbb_agreement b op (read_xreg h rs1) Hb).
  apply (sail_xunary_agrees fallback h s rs1 rd
    (eval_sail_extop_zbb b) HR).
Qed.

(* ------------------------------------------------------------------ *)
(* Immediate rotate forms: RORI / RORIW                               *)
(* ------------------------------------------------------------------ *)

Lemma zext64_low_n (n : N) (sh : bv n) (Hn : (n <= 64)%N) :
  bv_extract 0 n (zext64 sh) = sh.
Proof.
  apply bv_eq.
  unfold zext64.
  rewrite bv_extract_unsigned.
  rewrite bv_zero_extend_unsigned'.
  cbn [Z.of_N].
  rewrite Z.shiftr_0_r.
  rewrite (bv_wrap_small 64 (bv_unsigned sh)).
  2: { change (0 <= bv_unsigned sh < 2 ^ 64).
       pose proof (bv_unsigned_in_range n sh) as H.
       change (0 <= bv_unsigned sh < 2 ^ Z.of_N n) in H.
       assert (Hnz : Z.of_N n <= 64).
       { change (Z.of_N n <= Z.of_N 64).
         exact (proj1 (N2Z.inj_le n 64) Hn). }
       pose proof (Z.pow_le_mono_r 2 (Z.of_N n) 64 ltac:(lia) Hnz) as HP.
       lia. }
  rewrite (bv_wrap_small n (bv_unsigned sh)) by (apply bv_unsigned_in_range).
  reflexivity.
Qed.

Lemma zext64_low6_word (sh : mword 6) :
  bv_extract 0 6 (zext64 sh) = sh.
Proof.
  apply bv_eq.
  unfold zext64.
  rewrite bv_extract_unsigned, bv_zero_extend_unsigned'.
  cbn [Z.of_N].
  rewrite Z.shiftr_0_r.
  rewrite (bv_wrap_small 64 (bv_unsigned sh)).
  2: { change (0 <= bv_unsigned sh < 2 ^ 64).
       pose proof (bv_unsigned_in_range 6 sh) as H.
       change (0 <= bv_unsigned sh < 2 ^ 6) in H. lia. }
  exact (bv_wrap_bv_unsigned 6 sh).
Qed.

Lemma zext64_low5_word (sh : mword 5) :
  bv_extract 0 5 (zext64 sh) = sh.
Proof.
  apply bv_eq.
  unfold zext64.
  rewrite bv_extract_unsigned, bv_zero_extend_unsigned'.
  cbn [Z.of_N].
  rewrite Z.shiftr_0_r.
  rewrite (bv_wrap_small 64 (bv_unsigned sh)).
  2: { change (0 <= bv_unsigned sh < 2 ^ 64).
       pose proof (bv_unsigned_in_range 5 sh) as H.
       change (0 <= bv_unsigned sh < 2 ^ 5) in H. lia. }
  exact (bv_wrap_bv_unsigned 5 sh).
Qed.

Definition eval_sail_rori (sh : mword 6) (x : word64) : word64 :=
  @Sail.rotate_bits_right 64 6 x (@subrange_vec_dec 6 sh 5 0).

Definition eval_sail_roriw (sh : mword 5) (x : word64) : word64 :=
  Sail.sign_extend' 64
    (@Sail.rotate_bits_right 32 5 (@subrange_vec_dec 64 x 31 0) sh).

Lemma sail_low6_self (sh : mword 6) :
  @subrange_vec_dec 6 sh 5 0 = sh.
Proof.
  rewrite (sail_low6 6 sh).
  apply bv_eq. rewrite bv_extract_unsigned, Z.shiftr_0_r.
  rewrite (bv_wrap_small 6 (bv_unsigned sh)) by (apply bv_unsigned_in_range).
  reflexivity.
Qed.

Lemma eval_sail_rori_eq (sh : mword 6) (x : word64) :
  eval_sail_rori sh x =
    eval_bitmanip_bin BmROR x (zext64 sh).
Proof.
  unfold eval_sail_rori.
  rewrite sail_low6_self.
  cbn [eval_bitmanip_bin].
  rewrite zext64_low6_word.
  rewrite sail_rotate_right64.
  rewrite ror_or_expr.
  - reflexivity.
  - pose proof (bv_unsigned_in_range 6 sh) as H.
    unfold bv_modulus in H. cbn [Z.of_N] in H. lia.
Qed.

Lemma eval_sail_roriw_eq (sh : mword 5) (x : word64) :
  eval_sail_roriw sh x =
    eval_bitmanip_bin BmRORW x (zext64 sh).
Proof.
  unfold eval_sail_roriw.
  cbn [eval_bitmanip_bin].
  rewrite (sail_low32 64 x), zext64_low5_word.
  rewrite sail_rotate_right32.
  change (sext64
    (bv_or (bv_extract 0 32 x ≫ Z_to_bv 32 (bv_unsigned sh))
       (bv_extract 0 32 x ≪ Z_to_bv 32 (32 - bv_unsigned sh))) =
    sext64
      (if bv_unsigned sh =? 0
       then bv_extract 0 32 x
       else bv_or (bv_extract 0 32 x ≫ Z_to_bv 32 (bv_unsigned sh))
         (bv_extract 0 32 x ≪ Z_to_bv 32 (32 - bv_unsigned sh)))).
  apply f_equal.
  symmetry.
  apply (rorw_or_expr (bv_extract 0 32 x) (bv_unsigned sh)
    ltac:(pose proof (bv_unsigned_in_range 5 sh) as H;
          change (0 <= bv_unsigned sh < 32) in H; lia)).
Qed.

Lemma sail_rori_shape (sh : mword 6) rs1 rd :
  Sail.execute_RORI sh (ST.Regidx rs1) (ST.Regidx rd) =
    sail_xunary rs1 rd (eval_sail_rori sh).
Proof.
  unfold Sail.execute_RORI, eval_sail_rori, sail_xunary, Sail.log2_xlen, Sail.xlen.
  reflexivity.
Qed.

Lemma sail_roriw_shape (sh : mword 5) rs1 rd :
  Sail.execute_RORIW sh (ST.Regidx rs1) (ST.Regidx rd) =
    sail_xunary rs1 rd (eval_sail_roriw sh).
Proof.
  unfold Sail.execute_RORIW, eval_sail_roriw, sail_xunary.
  reflexivity.
Qed.

Theorem execute_rori_agrees fallback h s rs1 rd sh :
  R_xregs h s ->
  let v := eval_bitmanip_bin BmROR (read_xreg h rs1) (zext64 sh) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_RORI sh (ST.Regidx rs1) (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v. rewrite sail_rori_shape. unfold v.
  rewrite <- (eval_sail_rori_eq sh (read_xreg h rs1)).
  apply (sail_xunary_agrees fallback h s rs1 rd (eval_sail_rori sh) HR).
Qed.

Theorem execute_roriw_agrees fallback h s rs1 rd sh :
  R_xregs h s ->
  let v := eval_bitmanip_bin BmRORW (read_xreg h rs1) (zext64 sh) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_RORIW sh (ST.Regidx rs1) (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v. rewrite sail_roriw_shape. unfold v.
  rewrite <- (eval_sail_roriw_eq sh (read_xreg h rs1)).
  apply (sail_xunary_agrees fallback h s rs1 rd (eval_sail_roriw sh) HR).
Qed.

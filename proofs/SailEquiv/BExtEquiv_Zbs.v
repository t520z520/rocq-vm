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

(* Execution-body slice for the remaining Zbs forms.

   BExtEquiv_Op.v covers the Zbb register forms and Zbs BSET.  This file
   completes the Zbs slice:

     register forms: BCLR, BEXT, BINV, BSET   (Sail.execute_ZBS_RTYPE)
     immediate forms: BCLRI, BEXTI, BINVI, BSETI (Sail.execute_ZBS_IOP)

   The register proofs reuse [sail_zbs_mask_eq] from BExtEquiv_Op.v and
   the generic [sail_xbinary_agrees] bridge; the immediate proofs reuse
   the generic [sail_xunary_agrees] bridge.  The BEXT/BEXTI bit test is
   reduced to a single [Z.testbit] of the source word. *)

(* ------------------------------------------------------------------ *)
(* Small word and mask facts                                           *)
(* ------------------------------------------------------------------ *)

Lemma zeros64_unsigned : bv_unsigned (Sail.zeros' 64) = 0.
Proof. reflexivity. Qed.

Lemma bool_to_bv64_unsigned (b : bool) :
  bv_unsigned (bool_to_bv 64 b) = Z.b2z b.
Proof. destruct b; reflexivity. Qed.

Lemma sail_bool_extend64 (b : bool) :
  @Sail.zero_extend' 1 64 (Sail.bool_to_bit b) = bool_to_bv 64 b.
Proof. destruct b; apply bv_eq; reflexivity. Qed.

Lemma zext64_low6 (sh : mword 6) :
  bv_extract 0 6 (zext64 sh) = sh.
Proof.
  apply bv_eq.
  unfold zext64.
  rewrite bv_extract_unsigned.
  rewrite bv_zero_extend_unsigned'.
  cbn [Z.of_N].
  rewrite Z.shiftr_0_r.
  rewrite (bv_wrap_small 64 (bv_unsigned sh)) by
    (change (0 <= bv_unsigned sh < 2 ^ 64);
     pose proof (bv_unsigned_in_range 6 sh) as H;
     change (0 <= bv_unsigned sh < 2 ^ 6) in H; lia).
  exact (bv_wrap_bv_unsigned 6 sh).
Qed.

Lemma shiftl_one_unsigned (k : Z) (Hk : 0 <= k < 64) :
  bv_unsigned (bv_shiftl (Z_to_bv 64 1) (Z_to_bv 64 k)) = 2 ^ k.
Proof.
  rewrite bv_shiftl_unsigned.
  rewrite (Z_to_bv_small 64 1) by (change (0 <= 1 < 2 ^ 64); lia).
  rewrite (Z_to_bv_small 64 k) by (change (0 <= k < 2 ^ 64); lia).
  rewrite Z.shiftl_1_l.
  apply bv_wrap_small.
  change (0 <= 2 ^ k < 2 ^ 64).
  split.
  - apply Z.lt_le_incl; apply Z.pow_pos_nonneg; lia.
  - apply Z.pow_lt_mono_r; lia.
Qed.

Lemma zbs_mask_unsigned (y : word64) :
  bv_unsigned (sail_zbs_mask y) =
    2 ^ bv_unsigned (bv_extract 0 6 y).
Proof.
  rewrite sail_zbs_mask_eq.
  apply shiftl_one_unsigned.
  pose proof (bv_unsigned_in_range 6 (bv_extract 0 6 y)) as H.
  change (0 <= bv_unsigned (bv_extract 0 6 y) < 2 ^ 6) in H. lia.
Qed.

Lemma land_one_eq_b2z (a : Z) :
  Z.land a 1 = Z.b2z (Z.testbit a 0).
Proof.
  change (Z.land a 1) with (Z.land a (Z.ones 1)).
  rewrite Z.land_ones by lia.
  symmetry. apply Z.bit0_mod.
Qed.

(* ------------------------------------------------------------------ *)
(* BEXT bit equality                                                   *)
(* ------------------------------------------------------------------ *)

Lemma neq_and_mask_bit (x mask : word64) (k : Z)
    (Hk : 0 <= k < 64)
    (Hmask : mask = bv_shiftl (Z_to_bv 64 1) (Z_to_bv 64 k)) :
  @neq_vec 64 (@and_vec 64 x mask) (Sail.zeros' 64) =
    Z.testbit (bv_unsigned x) k.
Proof.
  assert (Hmk : bv_unsigned mask = 2 ^ k).
  { rewrite Hmask. now apply shiftl_one_unsigned. }
  unfold neq_vec.
  rewrite and_vec64.
  destruct (Z.testbit (bv_unsigned x) k) eqn:Hb.
  - apply negb_true_iff. rewrite eq_vec_false_iff. intro Heq.
    assert (Ht : Z.testbit (bv_unsigned (bv_and x mask)) k = true).
    { rewrite bv_and_unsigned, Hmk, Z.land_spec, Hb.
      rewrite (Z.pow2_bits_eqb k k) by lia.
      rewrite Z.eqb_refl. reflexivity. }
    rewrite Heq in Ht.
    change (Z.testbit 0 k = true) in Ht.
    rewrite Z.bits_0 in Ht. discriminate Ht.
  - apply negb_false_iff. rewrite eq_vec_true_iff.
    apply bv_eq.
    change (@bv_unsigned 64 (bv_and x mask) =
      @bv_unsigned 64 (Sail.zeros' 64)).
    rewrite bv_and_unsigned, Hmk.
    change (Z.land (bv_unsigned x) (2 ^ k) = 0).
    apply Z.bits_inj_0. intro n.
    rewrite Z.land_spec.
    destruct (Z.eq_dec n k) as [-> | Hne].
    + rewrite Hb. reflexivity.
    + rewrite Z.pow2_bits_false by (intro H; apply Hne; symmetry; exact H).
      rewrite andb_false_r. reflexivity.
Qed.

Lemma vm_bext_eq_bool (x : word64) (k : Z) (Hk : 0 <= k < 64) :
  bv_and (bv_shiftr x (Z_to_bv 64 k)) (Z_to_bv 64 1) =
    bool_to_bv 64 (Z.testbit (bv_unsigned x) k).
Proof.
  apply bv_eq.
  rewrite bv_and_unsigned, bv_shiftr_unsigned, bool_to_bv64_unsigned.
  rewrite (Z_to_bv_small 64 k) by (change (0 <= k < 2 ^ 64); lia).
  rewrite (Z_to_bv_small 64 1) by (change (0 <= 1 < 2 ^ 64); lia).
  rewrite land_one_eq_b2z.
  rewrite Z.shiftr_spec by lia.
  rewrite Z.add_0_l. reflexivity.
Qed.

Lemma bext_sail_eq_vm (x mask : word64) (k : Z)
    (Hk : 0 <= k < 64)
    (Hmask : mask = bv_shiftl (Z_to_bv 64 1) (Z_to_bv 64 k)) :
  @Sail.zero_extend' 1 64
    (Sail.bool_to_bit (@neq_vec 64 (@and_vec 64 x mask) (Sail.zeros' 64))) =
  bv_and (bv_shiftr x (Z_to_bv 64 k)) (Z_to_bv 64 1).
Proof.
  rewrite sail_bool_extend64, (neq_and_mask_bit x mask k Hk Hmask).
  symmetry. now apply vm_bext_eq_bool.
Qed.

(* ------------------------------------------------------------------ *)
(* Register forms                                                      *)
(* ------------------------------------------------------------------ *)

Definition vm_brop_zbs_all (b : ST.brop_zbs) (op : BitmanipBinOp) : Prop :=
  (b = ST.BCLR /\ op = BmBCLR) \/
  (b = ST.BEXT /\ op = BmBEXT) \/
  (b = ST.BINV /\ op = BmBINV) \/
  (b = ST.BSET /\ op = BmBSET).

Lemma eval_brop_zbs_bclr (x y : word64) :
  eval_sail_brop_zbs ST.BCLR x y = eval_bitmanip_bin BmBCLR x y.
Proof.
  cbn [eval_sail_brop_zbs eval_bitmanip_bin].
  rewrite sail_zbs_mask_eq, and_vec64, not_vec64. reflexivity.
Qed.

Lemma eval_brop_zbs_binv (x y : word64) :
  eval_sail_brop_zbs ST.BINV x y = eval_bitmanip_bin BmBINV x y.
Proof.
  cbn [eval_sail_brop_zbs eval_bitmanip_bin].
  rewrite sail_zbs_mask_eq, xor_vec64. reflexivity.
Qed.

Lemma eval_brop_zbs_bext (x y : word64) :
  eval_sail_brop_zbs ST.BEXT x y = eval_bitmanip_bin BmBEXT x y.
Proof.
  cbn [eval_sail_brop_zbs eval_bitmanip_bin].
  apply (bext_sail_eq_vm x (sail_zbs_mask y)
    (bv_unsigned (bv_extract 0 6 y))).
  - pose proof (bv_unsigned_in_range 6 (bv_extract 0 6 y)) as H.
    change (0 <= bv_unsigned (bv_extract 0 6 y) < 2 ^ 6) in H. lia.
  - apply sail_zbs_mask_eq.
Qed.

Lemma eval_brop_zbs_all_agreement (b : ST.brop_zbs) (op : BitmanipBinOp)
    (x y : word64) :
  vm_brop_zbs_all b op ->
  eval_sail_brop_zbs b x y = eval_bitmanip_bin op x y.
Proof.
  intros H.
  destruct H as [[-> ->] | [[-> ->] | [[-> ->] | [-> ->]]]].
  - apply eval_brop_zbs_bclr.
  - apply eval_brop_zbs_bext.
  - apply eval_brop_zbs_binv.
  - apply eval_brop_zbs_agreement. reflexivity.
Qed.

Theorem execute_zbs_rtype_all_agrees fallback h s rs1 rs2 rd b op :
  R_xregs h s ->
  vm_brop_zbs_all b op ->
  let v := eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_ZBS_RTYPE (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) b)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR Hb v. rewrite sail_zbs_rtype_shape. unfold v.
  rewrite <- (eval_brop_zbs_all_agreement b op
    (read_xreg h rs1) (read_xreg h rs2) Hb).
  apply sail_xbinary_agrees. exact HR.
Qed.

(* ------------------------------------------------------------------ *)
(* Immediate forms                                                     *)
(* ------------------------------------------------------------------ *)

Definition sail_zbs_imask (sh : mword 6) : word64 :=
  @riscv_extras.shift_bits_left 64 6 (@Sail.zero_extend' 1 64 ('b"1")) sh.

Definition eval_sail_biop_zbs (op : ST.biop_zbs) (x : word64) (sh : mword 6) :
    word64 :=
  let mask := sail_zbs_imask sh in
  match op with
  | ST.BCLRI => @and_vec 64 x (@not_vec 64 mask)
  | ST.BEXTI =>
      Sail.zero_extend' 64
        (Sail.bool_to_bit
          (@neq_vec 64 (@and_vec 64 x mask) (Sail.zeros' 64)))
  | ST.BINVI => @xor_vec 64 x mask
  | ST.BSETI => @or_vec 64 x mask
  end.

Definition vm_biop_zbs (a : ST.biop_zbs) (op : BitmanipBinOp) : Prop :=
  (a = ST.BCLRI /\ op = BmBCLR) \/
  (a = ST.BEXTI /\ op = BmBEXT) \/
  (a = ST.BINVI /\ op = BmBINV) \/
  (a = ST.BSETI /\ op = BmBSET).

Lemma sail_imask_eq (sh : mword 6) :
  sail_zbs_imask sh =
    bv_shiftl (Z_to_bv 64 1) (Z_to_bv 64 (bv_unsigned sh)).
Proof.
  unfold sail_zbs_imask.
  rewrite (sail_shift_left 64 6), sail_one_zext64.
  cbn [Z.to_N]. reflexivity.
Qed.

Lemma eval_biop_zbs_bclri (x : word64) (sh : mword 6) :
  eval_sail_biop_zbs ST.BCLRI x sh =
    eval_bitmanip_bin BmBCLR x (zext64 sh).
Proof.
  cbn [eval_sail_biop_zbs eval_bitmanip_bin].
  rewrite sail_imask_eq, zext64_low6, and_vec64, not_vec64. reflexivity.
Qed.

Lemma eval_biop_zbs_binvi (x : word64) (sh : mword 6) :
  eval_sail_biop_zbs ST.BINVI x sh =
    eval_bitmanip_bin BmBINV x (zext64 sh).
Proof.
  cbn [eval_sail_biop_zbs eval_bitmanip_bin].
  rewrite sail_imask_eq, zext64_low6, xor_vec64. reflexivity.
Qed.

Lemma eval_biop_zbs_bexti (x : word64) (sh : mword 6) :
  eval_sail_biop_zbs ST.BEXTI x sh =
    eval_bitmanip_bin BmBEXT x (zext64 sh).
Proof.
  cbn [eval_sail_biop_zbs eval_bitmanip_bin].
  rewrite zext64_low6, sail_imask_eq.
  apply (bext_sail_eq_vm x
    (bv_shiftl (Z_to_bv 64 1) (Z_to_bv 64 (bv_unsigned sh)))
    (bv_unsigned sh)).
  - pose proof (bv_unsigned_in_range 6 sh) as H.
    change (0 <= bv_unsigned sh < 2 ^ 6) in H. lia.
  - reflexivity.
Qed.

Lemma eval_biop_zbs_agreement (a : ST.biop_zbs) (op : BitmanipBinOp)
    (x : word64) (sh : mword 6) :
  vm_biop_zbs a op ->
  eval_sail_biop_zbs a x sh = eval_bitmanip_bin op x (zext64 sh).
Proof.
  intros H.
  destruct H as [[-> ->] | [[-> ->] | [[-> ->] | [-> ->]]]].
  - apply eval_biop_zbs_bclri.
  - apply eval_biop_zbs_bexti.
  - apply eval_biop_zbs_binvi.
  - cbn [eval_sail_biop_zbs eval_bitmanip_bin].
    rewrite sail_imask_eq, zext64_low6, or_vec64. reflexivity.
Qed.

Lemma sail_zbs_iop_shape (sh : mword 6) rs1 rd op :
  Sail.execute_ZBS_IOP sh (ST.Regidx rs1) (ST.Regidx rd) op =
    sail_xunary rs1 rd (fun x => eval_sail_biop_zbs op x sh).
Proof.
  destruct op; reflexivity.
Qed.

Theorem execute_zbs_iop_agrees fallback h s rs1 rd sh a op :
  R_xregs h s ->
  vm_biop_zbs a op ->
  let v := eval_bitmanip_bin op (read_xreg h rs1) (zext64 sh) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_ZBS_IOP sh (ST.Regidx rs1) (ST.Regidx rd) a)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR Ha v. rewrite sail_zbs_iop_shape. unfold v.
  rewrite <- (eval_biop_zbs_agreement a op (read_xreg h rs1) sh Ha).
  apply (sail_xunary_agrees fallback h s rs1 rd
    (fun x => eval_sail_biop_zbs a x sh) HR).
Qed.

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import FloatOps Hart CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv SailPostlude SailWordOps.

Module ST := HartStateEquiv.ST.
Module Sail := sail_riscv.
Open Scope Z_scope.

Lemma hsF : Sail.hartSupports ST.Ext_F = ST.returnM true.
Proof. unfold Sail.hartSupports, Sail._rec_hartSupports. cbn. reflexivity. Qed.
Lemma hsZ : Sail.hartSupports ST.Ext_Zfinx = ST.returnM false.
Proof. unfold Sail.hartSupports, Sail._rec_hartSupports. cbn. reflexivity. Qed.
Lemma hsD : Sail.hartSupports ST.Ext_D = ST.returnM true.
Proof. unfold Sail.hartSupports, Sail._rec_hartSupports. cbn. reflexivity. Qed.

Lemma fp_write_reg_runs fallback s r v :
  exists tr, sail_run (with_registers fallback) (ST.Defs.write_reg r v)
    s tt (ST.register_set r v s) tr.
Proof.
  eexists. eapply run_sail_sound with (fuel := 2%nat).
  cbn [run_sail with_registers ST.Defs.bind ST.Interface.iMon_bind
       ST.Defs.write_reg ST.Defs.returnm ST.returnM].
  reflexivity.
Qed.

Lemma sail_uint_unsigned5 (r : mword 5) : @uint 5 r = bv_unsigned r.
Proof.
  change (Z.of_N (Z.to_N (bv_unsigned r)) = bv_unsigned r).
  rewrite Z2N.id; [reflexivity|].
  apply (bv_unsigned_in_range _ r).
Qed.

Local Ltac split_z_interval z lo count :=
  lazymatch count with
  | O => lia
  | S ?n =>
    destruct (Z.eq_dec z lo) as [-> | ?];
    [| let next := eval compute in (lo + 1) in split_z_interval z next n]
  end.

Lemma rF_bits_shape (r : mword 5) :
  Sail.rF_bits (ST.Fregidx r) =
  ST.Defs.read_reg (ST.R_bitvector_64 (sail_freg r)).
Proof.
  unfold Sail.rF_bits, Sail.rF, sail_freg, sail_freg_names.
  rewrite hsF.
  rewrite sail_uint_unsigned5.
  destruct r as [n Hn].
  pose proof Hn as Hn'.
  apply (proj1 (bv_wf_in_range (MachineWord.Z_idx 5) n)) in Hn'.
  change (0 <= n < 32) in Hn'.
  let count := eval compute in 32%nat in split_z_interval n 0 count.
  all: cbn; reflexivity.
Qed.

Lemma wF_bits_shape (r : mword 5) (v : mword 64) :
  Sail.wF_bits (ST.Fregidx r) v =
  ST.Defs.bind (ST.Defs.write_reg (ST.R_bitvector_64 (sail_freg r)) v)
    (fun _ => Sail.dirty_fd_context tt).
Proof.
  unfold Sail.wF_bits, Sail.wF, sail_freg, sail_freg_names.
  rewrite hsF.
  rewrite sail_uint_unsigned5.
  cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.read_reg ST.Defs.write_reg
       ST.Defs.returnm ST.returnM ST.Defs.assert_exp' ST.Defs.assert_exp
       ST.Defs.and_boolM ST.Defs.or_boolM ST.not negb
       Sail.fregval_into_freg Sail.freg_write_callback].
  destruct r as [n Hn].
  pose proof Hn as Hn'.
  apply (proj1 (bv_wf_in_range (MachineWord.Z_idx 5) n)) in Hn'.
  change (0 <= n < 32) in Hn'.
  let count := eval compute in 32%nat in split_z_interval n 0 count.
  all: cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.write_reg
            ST.Defs.returnm ST.returnM sail_freg sail_freg_names];
       reflexivity.
Qed.

Definition fp_write_freg (s : ST.regstate) (r : freg_id) (v : word64) : ST.regstate :=
  HartStateEquiv.ST.register_set
    (HartStateEquiv.ST.R_bitvector_64 (sail_freg r)) v s.

Lemma fp_priv_write_freg s r v :
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) (fp_write_freg s r v) =
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) s.
Proof.
  unfold fp_write_freg.
  apply (register_lookup_set_other (ST.R_bitvector_64 (sail_freg r))
    (ST.R_Privilege ST.cur_privilege)).
  reflexivity.
Qed.

Lemma sail_high32_64 (x : mword 64) :
  subrange_vec_dec x 63 32 = bv_extract 32 32 x.
Proof.
  unfold subrange_vec_dec; rewrite autocast_refl; unfold to_word_idx;
  rewrite MachineWord.cast_idx_refl; reflexivity.
Qed.

Lemma ones32_eq : (Sail.ones 32) = @Z_to_bv (MachineWord.Z_idx 32) 0xFFFFFFFF.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma eq_vec_ones32 (x : mword 32) :
  @eq_vec 32 x (Sail.ones 32) = bool_decide (bv_unsigned x = 0xFFFFFFFF).
Proof.
  destruct (@eq_vec 32 x (Sail.ones 32)) eqn:E;
    destruct (bool_decide (bv_unsigned x = 0xFFFFFFFF)) eqn:B;
    try reflexivity; exfalso.
  - apply eq_vec_true_iff in E. subst x. rewrite ones32_eq, Z_to_bv_unsigned in B.
    vm_compute in B. discriminate B.
  - apply bool_decide_eq_true in B.
    apply eq_vec_false_iff in E. apply E.
    apply bv_eq. rewrite B.
    rewrite ones32_eq. rewrite Z_to_bv_unsigned. vm_compute. reflexivity.
Qed.

Lemma sail_canon32 : Sail.canonical_NaN 32 = canon_nan32.
Proof. vm_compute. reflexivity. Qed.

Lemma sail_nan_unbox32 (x : mword 64) :
  @Sail.nan_unbox 64 32 x = unbox_f32 x.
Proof.
  unfold Sail.nan_unbox, unbox_f32, is_nan_boxed.
  cbn [Z.eqb].
  rewrite sail_high32_64.
  rewrite eq_vec_ones32.
  unfold Sail.__id.
  cbn [Z.eqb Z.sub Pos.eqb].
  rewrite sail_canon32.
  replace (32 - 1) with 31 by reflexivity.
  rewrite (sail_low32 64 x).
  reflexivity.
Qed.

Lemma sail_nan_unbox64 (x : mword 64) :
  @Sail.nan_unbox 64 64 x = x.
Proof.
  unfold Sail.nan_unbox. cbn [Z.eqb]. rewrite autocast_refl. reflexivity.
Qed.

Lemma sail_nan_box32 (x : mword 32) :
  @Sail.nan_box 32 64 x = box_f32 x.
Proof.
  unfold Sail.nan_box, box_f32.
  unfold Sail.__id.
  replace (64 - 32) with 32 by reflexivity.
  rewrite ones32_eq. reflexivity.
Qed.

Definition sail_fread2 (s : ST.regstate) (r : freg_id) : word64 :=
  ST.register_lookup (ST.R_bitvector_64 (sail_freg r)) s.

Lemma fp_rF_bits_runs fallback s r :
  exists tr, sail_run (with_registers fallback) (Sail.rF_bits (ST.Fregidx r))
    s (sail_fread2 s r) s tr.
Proof.
  rewrite rF_bits_shape.
  destruct (sail_read_reg_runs fallback s (ST.R_bitvector_64 (sail_freg r))) as [tr H].
  exists tr. unfold sail_fread2. exact H.
Qed.

Lemma rF_S_shape (r : mword 5) :
  Sail.rF_S (ST.Fregidx r) =
  ST.Defs.bind (Sail.rF_bits (ST.Fregidx r)) (fun w =>
    ST.returnM (@Sail.nan_unbox 64 32 w)).
Proof.
  unfold Sail.rF_S.
  rewrite hsF, hsZ.
  cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.and_boolM ST.Defs.returnm
       ST.returnM ST.Defs.assert_exp' ST.Defs.assert_exp ST.not negb
       Sail.flen Z.geb Z.mul].
  reflexivity.
Qed.

Lemma wF_S_shape (r : mword 5) (v : mword 32) :
  Sail.wF_S (ST.Fregidx r) v =
  Sail.wF_bits (ST.Fregidx r) (@Sail.nan_box 32 64 v).
Proof.
  unfold Sail.wF_S.
  rewrite hsF, hsZ.
  cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.and_boolM ST.Defs.returnm
       ST.returnM ST.Defs.assert_exp' ST.Defs.assert_exp ST.not negb
       Sail.flen Z.geb Z.mul].
  reflexivity.
Qed.

Lemma rF_D_shape (r : mword 5) :
  Sail.rF_D (ST.Fregidx r) =
  ST.Defs.bind (Sail.rF_bits (ST.Fregidx r)) (fun w =>
    ST.returnM ((autocast (T := mword) w))).
Proof.
  unfold Sail.rF_D.
  rewrite hsF, hsZ.
  cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.and_boolM ST.Defs.returnm
       ST.returnM ST.Defs.assert_exp' ST.Defs.assert_exp ST.not negb
       Sail.flen Z.geb Z.mul].
  reflexivity.
Qed.

Lemma wF_D_shape (r : mword 5) (v : mword 64) :
  Sail.wF_D (ST.Fregidx r) v =
  Sail.wF_bits (ST.Fregidx r) ((autocast (T := mword) v)).
Proof.
  unfold Sail.wF_D.
  rewrite hsF, hsZ.
  cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.and_boolM ST.Defs.returnm
       ST.returnM ST.Defs.assert_exp' ST.Defs.assert_exp ST.not negb
       Sail.flen Z.geb Z.mul].
  reflexivity.
Qed.

Lemma sail_freg_ordinal (r : freg_id) :
  ST.num_of_register_bitvector_64 (sail_freg r) = bv_unsigned r + 96.
Proof.
  unfold sail_freg, sail_freg_names.
  destruct r as [n Hn].
  pose proof Hn as Hn'.
  apply (proj1 (bv_wf_in_range (MachineWord.Z_idx 5) n)) in Hn'.
  change (0 <= n < 32) in Hn'.
  let count := eval compute in 32%nat in split_z_interval n 0 count.
  all: cbn; reflexivity.
Qed.

Lemma sail_freg_inj r q : sail_freg r = sail_freg q -> r = q.
Proof.
  intro H. apply bv_eq.
  pose proof (sail_freg_ordinal r) as Hr.
  pose proof (sail_freg_ordinal q) as Hq.
  rewrite H in Hr. rewrite Hr in Hq. lia.
Qed.

Lemma fp_read_freg_write_same s r v :
  HartStateEquiv.ST.register_lookup
    (HartStateEquiv.ST.R_bitvector_64 (sail_freg r)) (fp_write_freg s r v) = v.
Proof.
  unfold fp_write_freg.
  apply HartStateEquiv.ST.register_lookup_set.
Qed.

Lemma fp_read_freg_write_other s r q v :
  q <> r ->
  HartStateEquiv.ST.register_lookup
    (HartStateEquiv.ST.R_bitvector_64 (sail_freg q)) (fp_write_freg s r v) =
  HartStateEquiv.ST.register_lookup
    (HartStateEquiv.ST.R_bitvector_64 (sail_freg q)) s.
Proof.
  intro Hne. unfold fp_write_freg.
  apply (HartStateEquiv.ST.irrelevant_register_set
    (HartStateEquiv.ST.R_bitvector_64 (sail_freg q))
    (HartStateEquiv.ST.R_bitvector_64 (sail_freg r)) s v).
  cbn [HartStateEquiv.ST.register_beq].
  apply Z.eqb_neq.
  intro Hnumeq.
  apply Hne. symmetry. apply sail_freg_inj.
  apply ST.num_of_register_bitvector_64_injective. symmetry. exact Hnumeq.
Qed.

Lemma sail_fread_write_same s r v :
  sail_fread (fp_write_freg s r v) r = v.
Proof. unfold sail_fread. apply fp_read_freg_write_same. Qed.

Lemma sail_fread_write_other s r q v :
  q <> r ->
  sail_fread (fp_write_freg s r v) q = sail_fread s q.
Proof.
  intro Hne. unfold sail_fread.
  apply fp_read_freg_write_other. exact Hne.
Qed.

Lemma R_fregs_write h s r v :
  R_fregs h s -> R_fregs (write_freg h r v)
    (fp_write_freg s r v).
Proof.
  intros HR q.
  destruct (decide (q = r)) as [->|Hne].
  - rewrite sail_fread_write_same.
    unfold write_freg. cbn.
    rewrite bool_decide_true by reflexivity. reflexivity.
  - rewrite sail_fread_write_other by exact Hne.
    rewrite <- HR.
    unfold write_freg. cbn.
    rewrite bool_decide_false by exact Hne. reflexivity.
Qed.

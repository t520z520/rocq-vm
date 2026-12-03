From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge HartStateEquiv
  SailPostlude FloatEquiv_Freg FloatEquiv_Dirty.

Module ST := HartStateEquiv.ST.
Module Sail := sail_riscv.
Open Scope Z_scope.

Lemma fp_num_mstatus : ST.num_of_register_bitvector_64 ST.mstatus = 2.
Proof. reflexivity. Qed.

Lemma fp_freg_beq_mstatus r :
  ST.register_beq (ST.R_bitvector_64 (sail_freg r)) fp_mstatus_reg = false.
Proof.
  cbn [ST.register_beq ST.register_bitvector_64_beq].
  apply Z.eqb_neq.
  intro H. pose proof (sail_freg_ordinal r) as Ho.
  change (ST.num_of_register_bitvector_64 (sail_freg r) =
          ST.num_of_register_bitvector_64 ST.mstatus) in H.
  change (ST.num_of_register_bitvector_64 (sail_freg r) =
          bv_unsigned r + 96) in Ho.
  rewrite Ho, fp_num_mstatus in H.
  pose proof (bv_unsigned_in_range 5 r) as Hb.
  change (0 <= bv_unsigned r < 32) in Hb. lia.
Qed.

Lemma fp_fcsr_dirty s v :
  ST.register_lookup fp_fcsr_reg (ST.register_set fp_fcsr_reg v s) = v.
Proof. apply register_lookup_set_same. Qed.

Lemma fp_fcsr_dirty_lookup s :
  ST.register_lookup fp_fcsr_reg (fp_dirty_fd s) = ST.register_lookup fp_fcsr_reg s.
Proof.
  unfold fp_dirty_fd.
  rewrite !(register_lookup_set_other fp_mstatus_reg fp_fcsr_reg) by reflexivity.
  reflexivity.
Qed.

Lemma fp_fcsr_write_freg s r v :
  ST.register_lookup fp_fcsr_reg (fp_write_freg s r v) =
  ST.register_lookup fp_fcsr_reg s.
Proof.
  unfold fp_write_freg.
  apply (register_lookup_set_other (ST.R_bitvector_64 (sail_freg r)) fp_fcsr_reg).
  reflexivity.
Qed.

Lemma fp_fcsr_accrue s fl :
  ST.register_lookup fp_fcsr_reg (fp_accrue_fflags s fl) =
  @update_subrange_vec_dec 32 (ST.register_lookup fp_fcsr_reg s) 4 0
    (@or_vec 5 (@subrange_vec_dec 32 (ST.register_lookup fp_fcsr_reg s) 4 0) fl).
Proof.
  unfold fp_accrue_fflags.
  destruct (@neq_vec 5 (fp_get_fflags (ST.register_lookup fp_fcsr_reg s))
    (@or_vec 5 (fp_get_fflags (ST.register_lookup fp_fcsr_reg s)) fl)).
  - unfold fp_dirty_fd.
    rewrite !(register_lookup_set_other fp_mstatus_reg fp_fcsr_reg) by reflexivity.
    unfold fp_get_fflags, fp_set_fflags. apply fp_fcsr_dirty.
  - unfold fp_get_fflags, fp_set_fflags.
    apply fp_fcsr_dirty.
Qed.

Lemma fp_sail_fread_dirty s :
  (forall r, sail_fread (fp_dirty_fd s) r = sail_fread s r).
Proof.
  intro r. unfold sail_fread, fp_dirty_fd.
  rewrite !(register_lookup_set_other fp_mstatus_reg (ST.R_bitvector_64 (sail_freg r)))
    by apply fp_freg_beq_mstatus.
  reflexivity.
Qed.

Lemma fp_sail_fread_accrue s fl :
  forall r, sail_fread (fp_accrue_fflags s fl) r = sail_fread s r.
Proof.
  intro r. unfold fp_accrue_fflags.
  destruct (@neq_vec 5 (fp_get_fflags (ST.register_lookup fp_fcsr_reg s))
    (@or_vec 5 (fp_get_fflags (ST.register_lookup fp_fcsr_reg s)) fl)).
  - rewrite fp_sail_fread_dirty. unfold fp_get_fflags, fp_set_fflags.
    unfold sail_fread, fp_write_freg.
    rewrite (register_lookup_set_other fp_fcsr_reg (ST.R_bitvector_64 (sail_freg r)))
      by reflexivity.
    reflexivity.
  - unfold fp_get_fflags, fp_set_fflags, sail_fread, fp_write_freg.
    rewrite (register_lookup_set_other fp_fcsr_reg (ST.R_bitvector_64 (sail_freg r)))
      by reflexivity.
    reflexivity.
Qed.

Lemma fp_priv_dirty s :
  ST.register_lookup fp_priv_reg (fp_dirty_fd s) = ST.register_lookup fp_priv_reg s.
Proof.
  unfold fp_dirty_fd.
  rewrite !(register_lookup_set_other fp_mstatus_reg fp_priv_reg) by reflexivity.
  reflexivity.
Qed.

Lemma fp_priv_accrue s fl :
  ST.register_lookup fp_priv_reg (fp_accrue_fflags s fl) =
  ST.register_lookup fp_priv_reg s.
Proof.
  unfold fp_accrue_fflags.
  destruct (@neq_vec 5 (fp_get_fflags (ST.register_lookup fp_fcsr_reg s))
    (@or_vec 5 (fp_get_fflags (ST.register_lookup fp_fcsr_reg s)) fl)).
  - rewrite fp_priv_dirty. unfold fp_get_fflags, fp_set_fflags, fp_write_freg.
    rewrite (register_lookup_set_other fp_fcsr_reg fp_priv_reg) by reflexivity.
    reflexivity.
  - unfold fp_get_fflags, fp_set_fflags, fp_write_freg.
    rewrite (register_lookup_set_other fp_fcsr_reg fp_priv_reg) by reflexivity.
    reflexivity.
Qed.

Lemma R_fregs_dirty h s : R_fregs h s -> R_fregs h (fp_dirty_fd s).
Proof.
  intros HR r. rewrite fp_sail_fread_dirty. apply HR.
Qed.

Lemma R_fregs_accrue h s fl : R_fregs h s -> R_fregs h (fp_accrue_fflags s fl).
Proof.
  intros HR r. rewrite fp_sail_fread_accrue. apply HR.
Qed.

Lemma csr_fcsr_dirty_fs0 cs : csr_fcsr (dirty_fs cs) = csr_fcsr cs.
Proof. reflexivity. Qed.

Lemma csr_fcsr_accrue_dirty cs fl :
  csr_fcsr (accrue_fflags (dirty_fs cs) fl) =
  csr_fcsr (accrue_fflags cs fl).
Proof.
  unfold accrue_fflags.
  rewrite !csr_fcsr_dirty_fs0.
  destruct (bool_decide (bv_or (bv_extract 0 5 (csr_fcsr cs)) fl <>
      bv_extract 0 5 (csr_fcsr cs))).
  all: cbn [csr_fcsr dirty_fs]; reflexivity.
Qed.

Lemma R_fcsr_accrue_dirty cs s fl
    (Hbridge : forall cs0 s0 fl0, R_fcsr cs0 s0 ->
       R_fcsr (accrue_fflags cs0 fl0) (fp_accrue_fflags s0 fl0))
    (H : R_fcsr cs s) :
  R_fcsr (accrue_fflags (dirty_fs cs) fl) (fp_accrue_fflags s fl).
Proof.
  pose proof (Hbridge cs s fl H) as Hb.
  unfold R_fcsr in *.
  rewrite csr_fcsr_accrue_dirty. exact Hb.
Qed.

Lemma R_fregs_set_csr h cs s : R_fregs h s -> R_fregs (set_csr h cs) s.
Proof. intros H. exact H. Qed.

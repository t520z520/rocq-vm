(** * Generated floating decoder guards when the architectural FS field is off *)
From Stdlib Require Import List Bool ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv MachineRegisterEquiv
  ScalarAccessFpSignEncoding FloatEquiv_Dirty PCBridge.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_sail_fp_fs_zero h s :
  R_hart h s ->
  fp_enabled (hart_csr h) = false ->
  Sail._get_Mstatus_FS (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) = Z_to_bv 2 0.
Proof.
  intros Hrel Hdisabled. unfold fp_enabled in Hdisabled.
  apply negb_false_iff in Hdisabled. apply bool_decide_eq_true_1 in Hdisabled.
  unfold mstatus_fs in Hdisabled.
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)).
  unfold Sail._get_Mstatus_FS, subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  change (bv_extract 13 2 (csr_mstatus (hart_csr h)) = Z_to_bv 2 0).
  apply bv_eq. now rewrite Hdisabled.
Qed.

Local Lemma scalar_sail_ext_f_runs_with_fs_zero fallback s :
  Sail._get_Mstatus_FS (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) = Z_to_bv 2 0 ->
  exists trace, sail_run (with_registers fallback) (Sail.currentlyEnabled ST.Ext_F)
    s false s trace.
Proof.
  intro Hfs.
  rewrite ScalarAccessFpSignEncoding.scalar_fp_currently_enabled_F_shape.
  destruct (SailPostlude.sail_read_reg_runs fallback s SailPostlude.sail_misa_reg)
    as (tm & Hmisa).
  destruct (SailPostlude.sail_read_reg_runs fallback s fp_mstatus_reg)
    as (tfs & Hmstatus).
  destruct (@eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1"))
    eqn:HmisaF.
  - exists (tm ++ (tfs ++ [])).
    eapply sail_run_bind; [exact Hmisa|]. cbn beta. rewrite HmisaF.
    eapply sail_run_bind; [exact Hmstatus|]. cbn beta.
    unfold fp_mstatus_reg. rewrite Hfs. constructor.
  - exists (tm ++ []).
    eapply sail_run_bind; [exact Hmisa|]. cbn beta. rewrite HmisaF. constructor.
Qed.

Lemma scalar_sail_ext_f_disabled_runs fallback h s :
  R_hart h s -> fp_enabled (hart_csr h) = false ->
  exists trace, sail_run (with_registers fallback) (Sail.currentlyEnabled ST.Ext_F)
    s false s trace.
Proof.
  intros Hrel Hdisabled. apply scalar_sail_ext_f_runs_with_fs_zero.
  exact (scalar_sail_fp_fs_zero h s Hrel Hdisabled).
Qed.

Theorem scalar_sail_single_fpu_disabled_runs fallback h s :
  R_hart h s -> fp_enabled (hart_csr h) = false ->
  exists trace, sail_run (with_registers fallback) (Sail.haveSingleFPU tt) s false s trace.
Proof.
  intros Hrel Hdisabled.
  destruct (scalar_sail_ext_f_disabled_runs fallback h s Hrel Hdisabled) as (tf & Hf).
  exists (tf ++ []). unfold Sail.haveSingleFPU, ST.Defs.or_boolM.
  eapply sail_run_bind; [exact Hf|]. constructor.
Qed.

Local Lemma scalar_sail_ext_d_runs_with_fs_zero fallback s :
  Sail._get_Mstatus_FS (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) = Z_to_bv 2 0 ->
  exists trace, sail_run (with_registers fallback) (Sail.currentlyEnabled ST.Ext_D)
    s false s trace.
Proof.
  intro Hfs.
  rewrite ScalarAccessFpSignEncoding.scalar_fp_currently_enabled_D_shape.
  destruct (SailPostlude.sail_read_reg_runs fallback s SailPostlude.sail_misa_reg)
    as (tm & Hmisa).
  destruct (@eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1"))
    eqn:Hd.
  - destruct (scalar_sail_ext_f_runs_with_fs_zero fallback s Hfs) as (tf & Hf).
    exists (tm ++ tf). eapply sail_run_bind; [exact Hmisa|].
    cbn beta. now rewrite Hd.
  - exists (tm ++ []). eapply sail_run_bind; [exact Hmisa|].
    cbn beta. rewrite Hd. constructor.
Qed.

Local Lemma scalar_sail_fp_memory_width_runs_with_fs_zero fallback s width :
  Sail._get_Mstatus_FS (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) = Z_to_bv 2 0 ->
  width = 4 \/ width = 8 ->
  exists trace, sail_run (with_registers fallback)
    (Sail.float_load_store_width_supported width) s false s trace.
Proof.
  intros Hfs [Hwidth | Hwidth]; subst width.
  - exact (scalar_sail_ext_f_runs_with_fs_zero fallback s Hfs).
  - exact (scalar_sail_ext_d_runs_with_fs_zero fallback s Hfs).
Qed.

Theorem scalar_sail_fp_memory_width_disabled_runs fallback h s width :
  R_hart h s -> fp_enabled (hart_csr h) = false ->
  width = 4 \/ width = 8 ->
  exists trace, sail_run (with_registers fallback)
    (Sail.float_load_store_width_supported width) s false s trace.
Proof.
  intros Hrel Hdisabled.
  apply scalar_sail_fp_memory_width_runs_with_fs_zero.
  exact (scalar_sail_fp_fs_zero h s Hrel Hdisabled).
Qed.

Theorem scalar_sail_fp_memory_width_disabled_before_nextpc fallback h s pc width :
  R_hart h (put_sail_nextpc s pc) -> fp_enabled (hart_csr h) = false ->
  width = 4 \/ width = 8 ->
  exists trace, sail_run (with_registers fallback)
    (Sail.float_load_store_width_supported width) s false s trace.
Proof.
  intros Hrel Hdisabled.
  apply scalar_sail_fp_memory_width_runs_with_fs_zero.
  pose proof (scalar_sail_fp_fs_zero h _ Hrel Hdisabled) as Hfs.
  unfold put_sail_nextpc in Hfs.
  rewrite register_lookup_set_other in Hfs by reflexivity.
  exact Hfs.
Qed.

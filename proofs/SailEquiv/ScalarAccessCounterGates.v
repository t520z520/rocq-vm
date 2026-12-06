(** * Counter samples are stable across scalar translation and integer writes *)
From Stdlib Require Import ZArith Lia.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge ClockBridge PCBridge FenceEquiv
  HartStateEquiv ScalarAccessLoadState XRegBridge EcallEbreakEquiv.

Open Scope Z_scope.

Definition scalar_fetch_data_reg_frame (s s' : ST.regstate) : Prop :=
  forall r, r <> sail_tlb_reg -> r <> sail_nextpc_reg ->
    ST.register_lookup r s' = ST.register_lookup r s.

Lemma scalar_fetch_data_reg_frame_nextpc s next :
  scalar_fetch_data_reg_frame s (put_sail_nextpc s next).
Proof.
  intros r _ Hnext. unfold put_sail_nextpc.
  apply register_lookup_set_other. now apply EcallEbreakEquiv.register_beq_false_of_neq.
Qed.

Lemma scalar_fetch_data_reg_frame_trans s s' s'' :
  scalar_fetch_data_reg_frame s s' -> scalar_fetch_data_reg_frame s' s'' ->
  scalar_fetch_data_reg_frame s s''.
Proof. intros Hfirst Hsecond r Htlb Hpc. rewrite Hsecond, Hfirst by assumption. reflexivity. Qed.

Theorem scalar_counter_gates_after_fetch_data cs s s' :
  let priv := ST.register_lookup sail_priv_reg s in
  R_counter_inhibit cs s ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s) priv = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s) priv = ('b"0") ->
  scalar_fetch_data_reg_frame (sample_retirement_state s) s' ->
  clock_gate s' (ST.register_lookup sail_priv_reg s') =
    negb (bv_bit (csr_mcountinhibit cs) 0) /\
  ST.register_lookup sail_minstret_increment_reg s' = negb (bv_bit (csr_mcountinhibit cs) 2).
Proof.
  intros priv Hinh Hcy Hir Hframe. split.
  - unfold clock_gate. rewrite !Hframe by discriminate.
    rewrite !sample_retirement_lookup_other by reflexivity.
    exact (clock_gate_agrees cs s priv Hinh Hcy).
  - rewrite Hframe by discriminate. rewrite sample_retirement_latch.
    exact (retire_gate_agrees cs s priv Hinh Hir).
Qed.

Theorem scalar_counter_gates_after_load_write cs s s' rd (value : word64) :
  let priv := ST.register_lookup sail_priv_reg s in
  let final := sail_xwrite s' rd value in
  R_counter_inhibit cs s ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s) priv = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s) priv = ('b"0") ->
  scalar_fetch_data_reg_frame (sample_retirement_state s) s' ->
  clock_gate final (ST.register_lookup sail_priv_reg final) =
    negb (bv_bit (csr_mcountinhibit cs) 0) /\
  ST.register_lookup sail_minstret_increment_reg final = negb (bv_bit (csr_mcountinhibit cs) 2).
Proof.
  intros priv final Hinh Hcy Hir Hframe.
  destruct (scalar_counter_gates_after_fetch_data cs s s' Hinh Hcy Hir Hframe) as [Hcycle Hretire].
  unfold final. split.
  - unfold clock_gate. fold sail_mcountinhibit_reg.
    rewrite (sail_xwrite_lookup_other_number s' rd value ST.mcyclecfg) by
      (cbn [ST.num_of_register_bitvector_64]; lia).
    rewrite (sail_xwrite_lookup_other_bucket s' rd value sail_priv_reg) by (intros; discriminate).
    rewrite (sail_xwrite_lookup_other_bucket s' rd value sail_mcountinhibit_reg) by (intros; discriminate).
    exact Hcycle.
  - rewrite (sail_xwrite_lookup_other_bucket s' rd value sail_minstret_increment_reg) by (intros; discriminate).
    exact Hretire.
Qed.

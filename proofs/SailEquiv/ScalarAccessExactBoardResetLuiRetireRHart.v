(** Lightweight relational postlude for the cold-reset LUI retirement.
    Fetch/decode and the concrete reset records stay outside this lemma. *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart CSR.
From RocqVMProofs.SailEquiv Require Import
  SailBridge ClockBridge HartStateEquiv XRegBridge ScalarAccessLoadState
  ScalarAccessRetiredState ScalarAccessCounterGates PCBridge TryStepSuccess.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_lui_retirement_rhart
    (hread : HartState) (s_irq fetched : ST.regstate)
    (rd : reg_id) (value : word64) :
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  R_hart hread entry ->
  R_counter_inhibit (hart_csr hread) s_irq ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  scalar_fetch_data_reg_frame (sample_retirement_state s_irq) entry ->
  R_hart
    (retire_to (write_xreg hread rd value) (bv_add_Z (hart_pc hread) 4))
    (tick_clock_state
      (successful_try_step_state (sail_xwrite entry rd value))).
Proof.
  intros entry Hentry Hinh Hcycle_filter Hretire_filter Hframe.
  destruct (scalar_counter_gates_after_load_write (hart_csr hread) s_irq
    entry rd value Hinh Hcycle_filter Hretire_filter Hframe) as [Hcycle Hretire].
  pose proof (R_hart_write_xreg hread entry rd value Hentry) as Hwritten.
  assert (Hcsr : hart_csr (write_xreg hread rd value) = hart_csr hread).
  { unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  rewrite <- Hcsr in Hcycle, Hretire.
  pose proof (R_hart_no_trigger_index _ _ Hwritten) as Htrigger.
  assert (Hnext : sail_nextpc (sail_xwrite entry rd value) =
      bv_add_Z (hart_pc hread) 4).
  { rewrite xwrite_preserves_sail_nextpc.
    unfold entry. rewrite sail_nextpc_put_nextpc.
    pose proof (R_hart_pc _ _ Hentry) as Hpc.
    unfold R_pc, entry in Hpc. rewrite sail_pc_put_nextpc in Hpc.
    rewrite Hpc.
    change (@add_vec_int 64 (sail_pc fetched) 4 =
      bv_add_Z (sail_pc fetched) 4).
    change (bv_add (sail_pc fetched) (Z_to_bv 64 4) =
      bv_add_Z (sail_pc fetched) 4).
    apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity. }
  pose proof (scalar_retire_to_hart_agrees
    (write_xreg hread rd value) (sail_xwrite entry rd value)
    Hwritten Hcycle Hretire Htrigger) as Hfinal.
  now rewrite Hnext in Hfinal.
Qed.

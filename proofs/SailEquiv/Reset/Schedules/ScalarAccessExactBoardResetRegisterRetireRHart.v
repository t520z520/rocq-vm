(** Clocked register-write retirement at exact-board reset for either instruction length. *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart CSR.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge ClockBridge PCBridge TryStepSuccess HartStateEquiv XRegBridge
  ScalarAccessSourceBoardMacro ScalarAccessLoadState ScalarAccessFetchDataFrame ScalarAccessRetiredState
  ScalarAccessCounterGates ScalarAccessUpdateMip IrqEquivUpdateFull ScalarAccessBoardClockProfile
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardInitialBare
  ScalarAccessExactBoardResetSyncCacheBoundary
  PrivEquiv_MretSretMacro.


Open Scope Z_scope.

Theorem scalar_exact_board_reset_register_retirement_rhart
    ram disk sectors filled (rd : reg_id) (value : word64) (length : Z) :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let hread := set_icache (set_tlb h (hart_tlb h)) filled in
  let entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) length) in
  R_hart
    (retire_to (write_xreg hread rd value) (bv_add_Z (hart_pc h) length))
    (tick_clock_state
      (successful_try_step_state (sail_xwrite entry rd value))).
Proof.
  intros sys h s s_irq sampled hread entry.
  pose proof (scalar_exact_board_reset_sync_cache_boundary ram disk sectors filled)
    as Hboundary.
  cbv zeta in Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000
    (scalar_source_board hread sys (sys_ram sys)) hread s) in Hboundary.
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000
    (scalar_source_board hread sys (sys_ram sys)) hread s 0 false Hboundary)
    as (_ & _ & _ & Hsampled & _ & _ & _ & _).
  assert (Hentry : R_hart hread entry).
  { unfold entry. now apply R_hart_put_sail_nextpc. }
  assert (Hframe : scalar_fetch_data_reg_frame sampled entry).
  { unfold sampled, s_irq, entry. apply scalar_fetch_data_reg_frame_nextpc. }
  pose proof (R_hart_counter_inhibit hread s
    (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hinh.
  unfold R_counter_inhibit in Hinh.
  assert (Hinh_irq : R_counter_inhibit (hart_csr hread) s_irq).
  { unfold R_counter_inhibit, s_irq, sail_mip_before_callback.
    rewrite register_lookup_set_other by reflexivity.
    exact Hinh. }
  pose proof (scalar_exact_boundary_clock _ _ _ _ Hboundary) as Hclock.
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { unfold scalar_board_clock_filters_clear in *.
    unfold s_irq, sail_mip_before_callback.
    destruct Hclock as [Hcycle Hretire]. split;
      rewrite register_lookup_set_other by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq
    (SailBridge.ST.register_lookup sail_priv_reg s_irq) Hzero_irq)
    as [Hcycle Hretire].
  destruct (scalar_counter_gates_after_load_write (hart_csr hread) s_irq
    entry rd value Hinh_irq Hcycle Hretire Hframe) as [Hcycle_after Hretire_after].
  pose proof (R_hart_write_xreg hread entry rd value Hentry) as Hwritten.
  assert (Hcsr : hart_csr (write_xreg hread rd value) = hart_csr hread).
  { unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  rewrite <- Hcsr in Hcycle_after, Hretire_after.
  assert (Hnext : sail_nextpc (sail_xwrite entry rd value) =
      bv_add_Z (hart_pc h) length).
  { rewrite xwrite_preserves_sail_nextpc.
    unfold entry. rewrite sail_nextpc_put_nextpc.
    pose proof (R_hart_pc _ _ Hsampled) as Hpc.
    change (hart_pc h = sail_pc sampled) in Hpc.
    rewrite Hpc.
    change (bv_add (sail_pc sampled) (Z_to_bv 64 length) =
      bv_add_Z (sail_pc sampled) length).
    apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned.
    apply bv_wrap_add_idemp_r. }
  pose proof (scalar_retire_to_hart_agrees
    (write_xreg hread rd value) (sail_xwrite entry rd value)
    Hwritten Hcycle_after Hretire_after (R_hart_no_trigger_index _ _ Hwritten)) as Hfinal.
  now rewrite Hnext in Hfinal.
Qed.

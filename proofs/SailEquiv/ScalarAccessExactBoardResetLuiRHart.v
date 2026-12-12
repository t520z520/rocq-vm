(** Concrete cold-reset LUI retirement postlude for an arbitrary fetched
    instruction cache, destination register, and result value. *)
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
  ScalarAccessExactBoardResetLuiRetireRHart PrivEquiv_MretSretMacro.

Module ST := sail_riscv_types.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_lui_retirement_rhart_concrete
    ram disk sectors filled (rd : reg_id) (value : word64) :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let hread := set_icache (set_tlb h (hart_tlb h)) filled in
  let entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4) in
  R_hart
    (retire_to (write_xreg hread rd value) (bv_add_Z (hart_pc h) 4))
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
    (ST.register_lookup sail_priv_reg s_irq) Hzero_irq)
    as [Hcycle Hretire].
  exact (scalar_exact_board_reset_lui_retirement_rhart
    hread s_irq sampled rd value Hentry Hinh_irq Hcycle Hretire Hframe).
Qed.

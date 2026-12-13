(** * Bare first-instruction facts at the initialized Sail board boundary *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.Bus Require Import SailInterruptGenerator.
From RocqVM.ISA Require Import Hart CSR Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge ClockBridge SailBoardInputs
  ScalarAccessBoardBoundary ScalarAccessBoardInitialBoundary ScalarAccessActualResetCache
  ScalarAccessUpdateMip IrqEquivSelect IrqEquivUpdateFull ActualResetRHart MacroSchedule
  ScalarPagingProfilePreservation SatpModePreservation.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_board_reset_sys (ram_size : Z) (ram : RamState)
    (disk : gmap Z byte) (sectors : Z) : SysState :=
  init_sys_state (sail_rva20s64_board_config ram_size)
    ActualResetRHart.reset_pc [] ram disk sectors.

Definition scalar_board_reset_hart : HartState :=
  init_hart_state ActualResetRHart.reset_pc ActualResetRHart.reset_dtb 0.

Definition scalar_board_reset_sail_state (ram_size : Z) : ST.regstate :=
  scalar_actual_reset_board_state ram_size.

Lemma scalar_board_reset_pc_aligned :
  Z.rem (bv_unsigned (hart_pc scalar_board_reset_hart)) 4 = 0.
Proof. reflexivity. Qed.

Lemma scalar_board_reset_pc_in_ram ram_size :
  4 <= ram_size <= 0x80000000 ->
  range_contains 0x80000000 ram_size (hart_pc scalar_board_reset_hart) W4 = true.
Proof.
  intro Hsize. unfold range_contains.
  apply bool_decide_eq_true_2.
  change (0x80000000 <= 0x80000000 /\
    0x80000000 + 4 <= 0x80000000 + ram_size).
  split; lia.
Qed.

Lemma scalar_board_reset_hart_quiescent :
  hart_wait scalar_board_reset_hart = false /\
  hart_sbuf scalar_board_reset_hart = [] /\
  hart_priv scalar_board_reset_hart = PrivM.
Proof. repeat split; reflexivity. Qed.

Lemma scalar_board_reset_pending_interrupt_none ram_size ram disk sectors :
  select_pending_interrupt
    (hart_csr scalar_board_reset_hart) (hart_priv scalar_board_reset_hart)
    (input_hart_irqs (sail_board_macro_input ram_size
      (scalar_board_reset_sys ram_size ram disk sectors) 0 false))
    (input_mtime (sail_board_macro_input ram_size
      (scalar_board_reset_sys ram_size ram disk sectors) 0 false)) = None.
Proof.
  unfold scalar_board_reset_hart, scalar_board_reset_sys, sail_board_macro_input,
    input_hart_irqs, with_wfi_exit, input_mtime, derive_irqs, sail_sig_irq_input,
    init_sys_state, init_hart_state, init_csr_state, init_clint_state,
    init_sail_sig_state, select_pending_interrupt, pending_interrupts.
  vm_compute. reflexivity.
Qed.

Lemma scalar_board_reset_filter_registers_clear ram_size :
  ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg)
      (scalar_board_reset_sail_state ram_size) = Z_to_bv 64 0 /\
  ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg)
      (scalar_board_reset_sail_state ram_size) = Z_to_bv 64 0.
Proof.
  unfold scalar_board_reset_sail_state, scalar_actual_reset_board_state.
  pose proof scalar_actual_reset_clock_filters_clear as [Hcycle Hretire].
  split.
  - do 10 rewrite register_lookup_set_other
      by reflexivity.
    exact Hcycle.
  - do 10 rewrite register_lookup_set_other
      by reflexivity.
    exact Hretire.
Qed.

Lemma scalar_board_reset_sampled_filter_registers_clear ram_size :
  ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg)
      (sail_mip_before_callback (scalar_board_reset_sail_state ram_size)) = Z_to_bv 64 0 /\
  ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg)
      (sail_mip_before_callback (scalar_board_reset_sail_state ram_size)) = Z_to_bv 64 0.
Proof.
  unfold sail_mip_before_callback.
  rewrite !register_lookup_set_other by reflexivity.
  apply scalar_board_reset_filter_registers_clear.
Qed.

Theorem scalar_board_reset_starts_at_bare_boundary ram_size ram disk sectors :
  4 <= ram_size <= 0x80000000 ->
  R_scalar_board_boundary
    (scalar_board_reset_sys ram_size ram disk sectors)
    scalar_board_reset_hart (scalar_board_reset_sail_state ram_size) /\
  Z.rem (bv_unsigned (hart_pc scalar_board_reset_hart)) 4 = 0 /\
  range_contains 0x80000000 ram_size (hart_pc scalar_board_reset_hart) W4 = true /\
  hart_wait scalar_board_reset_hart = false /\
  hart_sbuf scalar_board_reset_hart = [] /\
  select_pending_interrupt
    (hart_csr scalar_board_reset_hart) (hart_priv scalar_board_reset_hart)
    (input_hart_irqs (sail_board_macro_input ram_size
      (scalar_board_reset_sys ram_size ram disk sectors) 0 false))
    (input_mtime (sail_board_macro_input ram_size
      (scalar_board_reset_sys ram_size ram disk sectors) 0 false)) = None /\
  ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg)
      (sail_mip_before_callback (scalar_board_reset_sail_state ram_size)) = Z_to_bv 64 0 /\
  ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg)
      (sail_mip_before_callback (scalar_board_reset_sail_state ram_size)) = Z_to_bv 64 0.
Proof.
  intro Hsize. split.
  - unfold scalar_board_reset_sys, scalar_board_reset_hart, scalar_board_reset_sail_state.
    apply scalar_actual_reset_establishes_board_boundary. lia.
  - split; [apply scalar_board_reset_pc_aligned|].
    split; [now apply scalar_board_reset_pc_in_ram|].
    split; [exact (proj1 scalar_board_reset_hart_quiescent)|].
    split; [exact (proj1 (proj2 scalar_board_reset_hart_quiescent))|].
    split; [apply scalar_board_reset_pending_interrupt_none|].
    split; [exact (proj1 (scalar_board_reset_sampled_filter_registers_clear ram_size))|].
    exact (proj2 (scalar_board_reset_sampled_filter_registers_clear ram_size)).
Qed.

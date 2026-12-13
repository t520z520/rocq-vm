(** * Slot 16 event safety for interrupt sampling and dispatch at exact cold reset *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv SailIrqUpdate IrqEquivUpdateFull IrqEquivTimerProfile
  ScalarAccessUpdateMipRegisterFrame ScalarAccessUpdateMipSlot16Trace
  ScalarAccessPmaRangeComposition
  ScalarAccessPmpSlot16Trace ScalarAccessDispatchSlot16Trace
  MachineRegisterEquiv
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.

Local Definition reset_fence_board := sail_rva20s64_board_config 0x80000000.
Local Definition reset_fence_handle := sail_scalar_physical_effects reset_fence_board.

Theorem scalar_exact_board_reset_slot16_dispatch_phases
    ram disk sectors :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state irq in
  exists ti td treenter,
    sail_run reset_fence_handle (Sail.update_mip tt) (s, mem) tt (irq, mem) ti /\
    Forall scalar_pmp_slot16_event_safe ti /\
    ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt /\
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg irq = None /\
    sail_run reset_fence_handle (Sail.dispatchInterrupt ST.Machine)
      (sampled, mem) None (sampled, mem) td /\
    Forall scalar_pmp_slot16_event_safe td /\
    sail_run reset_fence_handle (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
      (sampled, mem) false (sampled, mem) treenter.
Proof.
  intros sys h s mem irq sampled.
  assert (Hsize : 4 <= 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors Hsize)
    as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { rewrite (scalar_exact_board_boundary_misa _ _ _ _ Hboundary). reflexivity. }
  destruct (sail_update_mip_slot16_safe_run reject_effects s HS)
    as (ti & Hupdate_pure & Hsafe_ti).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    reset_fence_board mem _ _ _ _ _ _ Hupdate_pure) as Hupdate.
  assert (Hmie : ST.register_lookup r_mie s = sail_zero64).
  { change (ST.register_lookup (ST.R_bitvector_64 ST.mie) s = sail_zero64).
    rewrite (R_mc_mie _ _ (R_hart_machine_csrs _ _ Hhart)). reflexivity. }
  assert (Hsample_mie : ST.register_lookup r_mie sampled = sail_zero64).
  { exact (eq_trans (sail_scalar_sample_after_update_mip_register_frame
      reset_fence_board s mem irq ti r_mie HS eq_refl eq_refl Hupdate) Hmie). }
  destruct (sail_scalar_dispatch_zero_mie_safe_run reset_fence_board ST.Machine
    sampled mem Hsample_mie) as (td & Hdispatch & Hsafe_td).
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg irq =
      ST.HART_ACTIVE tt).
  { pose proof (sail_scalar_sample_after_update_mip_register_frame reset_fence_board
      s mem irq ti SailPostlude.sail_hart_state_reg HS eq_refl eq_refl Hupdate) as Hframe.
    rewrite sample_retirement_lookup_other in Hframe by reflexivity.
    exact (eq_trans Hframe (R_hart_active h s Hhart eq_refl)). }
  assert (Htrigger_irq : ST.register_lookup SailPostlude.sail_written_trigger_index_reg irq = None).
  { pose proof (sail_scalar_sample_after_update_mip_register_frame reset_fence_board
      s mem irq ti SailPostlude.sail_written_trigger_index_reg HS eq_refl eq_refl Hupdate) as Hframe.
    rewrite sample_retirement_lookup_other in Hframe by reflexivity.
    exact (eq_trans Hframe (R_hart_no_trigger_index h s Hhart)). }
  assert (Hreenter : sail_run reset_fence_handle
      (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
      (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  exists ti, td, []. repeat split; try assumption.
Qed.

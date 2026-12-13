(** * Recover the generated fetch of an observed exact-board retirement *)
From Stdlib Require Import ZArith.
From SailStdpp Require Import MachineWord Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs SailPostlude
  HartStateEquiv ClockBridge BoundaryOutcomeAgreement SeqMacroOutcome
  IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessUpdateMip MacroSchedule
  ScalarAccessObservedRetirementActive ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessSampledActiveInversion
  ScalarAccessActiveFetchInversion.

Open Scope Z_scope.

Theorem scalar_exact_board_observed_retirement_fetch sys h s step_no waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state irq in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  exists fetched fetch_result t_fetch,
    sail_run handle (Sail.fetch tt) (sampled, mem) fetch_result fetched t_fetch.
Proof.
  intros board handle mem irq sampled Hboundary Hmacro Hretired.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (scalar_source_hart_active_from_retirement handle step_no false h s mem
    waiting trace Hhart Hretired) as Hactive.
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final
    final_mem trace Hboundary Hactive Hmacro Hretired) as Hnone.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @Operators_mwords.eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
      (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa; reflexivity).
  destruct (sail_scalar_update_mip_and_sampled_dispatch_none 0x80000000 sys step_no false
    h s mem Hhart HS (scalar_exact_boundary_devices _ _ _ _ Hboundary)
    (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) Hnone)
    as (t_update & t_dispatch & Hupdate & Hdispatch & Hsampled).
  destruct (sail_macro_sampled_active_inversion board step_no false (fun _ => true)
    s mem irq waiting final final_mem trace t_update Hupdate
    (R_hart_active h sampled Hsampled Hactive) Hmacro)
    as (observed & executed & t_active & Hrun).
  exact (sail_scalar_run_hart_active_fetch_inversion board step_no sampled mem
    t_dispatch observed executed t_active Hdispatch Hrun).
Qed.

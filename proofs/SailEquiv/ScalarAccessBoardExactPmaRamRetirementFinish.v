(** * Realize the exact source board endpoint from a reflected RAM retirement *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv FenceEquiv PCBridge ClockBridge
  XRegBridge LrScEquiv WfiBoundary TryStepSuccess IrqEquivUpdateFull SeqMacroOutcome
  ScalarAccessBoardScalarSetup ScalarAccessBoardSoftwareMip ScalarAccessSourceBoardMacro
  ScalarAccessSourceRamTrace ScalarAccessBoardControls ScalarAccessBoardBoundary
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile ScalarAccessBoardPostlude
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessDirectTranslationCache ScalarAccessUpdateMip SailBoardInputs ScalarAccessLoadState.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_ram_retirement_finish `{FloatOps}
    sys h s step_no retire fetch_txns data_txns after_ram final trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let sys_final := scalar_source_board_tick (scalar_source_board retire sys after_ram) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait retire = false ->
  Forall scalar_ram_load_store_success (fetch_txns ++ data_txns) ->
  hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
    (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h (sys_ram sys)
    (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retire after_ram ->
  R_hart retire final ->
  R_scalar_direct_translation_cache (hart_tlb retire) final ->
  scalar_mip_software_frame (hart_csr retire) final ->
  scalar_board_controls_preserved s final ->
  R_sail_board_devices sys_final final ->
  R_sail_reservation (hart_reservation retire) final ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0 ->
  sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
    s mem false final (mkSailPhysicalMemory (sys_rom sys) after_ram) trace ->
  scalar_board_clocked_macro_execution board step_no sys h s sys_final retire final /\
  R_scalar_exact_board_boundary 0x80000000 sys_final retire final.
Proof.
  intros board cfg mem sys_final Hboundary Hwait Hsafe Hsource Hrelated Hfinal_cache
    Hfinal_mip Hfinal_controls Hdevices Hreservation_final Hmhartid_final Hrun.
  destruct Hboundary as [Hsingle Hhart0 Hempty Hrel Hdev Hinitial_cache Hcontrols
    Hsoftware Hwaiting Hreservation Hzero Hmisa Hmhartid].
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys_final).
  { eapply (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000)
      with (observation := mkHartMacroObservation HRetired (fetch_txns ++ data_txns)); [..|exact Hsource].
    - apply scalar_sail_board_ram_trace_routes.
    - exact Hsingle.
    - exact Hhart0.
    - eapply scalar_hart_ram_macro_trace_routable; [exact Hsafe|exact Hsource]. }
  pose proof (R_hart_sbuf_nil _ _ Hrelated) as Hfinal_empty.
  split.
  - apply scalar_board_clocked_macro_from_controls; [|exact Hfinal_controls].
    eapply (scalar_board_macro_execution_from_ram_postlude board step_no sys h s retire final
      after_ram trace); eassumption.
  - assert (Hwait_final : R_wfi_boundary retire final) by now apply R_wfi_boundary_active.
    constructor; try assumption.
    + intros hid Hhid.
      change (<[0%nat := retire]> (sys_harts sys) !! hid = None).
      rewrite lookup_insert_ne by congruence. now apply Hsingle.
    + change (<[0%nat := retire]> (sys_harts sys) !! 0%nat = Some retire). apply lookup_insert_eq.
    + eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
      intros r Hin. apply Hfinal_controls.
      unfold scalar_exact_board_sv39_control_registers in Hin.
      unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto.
    + exact (scalar_board_clock_filters_preserved s final Hfinal_controls Hzero).
    + exact (scalar_board_silent_schedule_preserves_misa board sys sys_final Hschedule Hmisa).
Qed.

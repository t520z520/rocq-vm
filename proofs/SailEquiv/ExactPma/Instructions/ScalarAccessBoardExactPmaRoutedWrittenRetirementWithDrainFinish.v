(** * Realize the exact source board endpoint from a reflected routed retirement with routed memory updates *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaMixedStoreDrain SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv FenceEquiv PCBridge ClockBridge
  XRegBridge LrScEquiv WfiBoundary TryStepSuccess IrqEquivUpdateFull SeqMacroOutcome
  ScalarAccessBoardScalarSetup ScalarAccessBoardSoftwareMip ScalarAccessSourceBoardMacro
  ScalarAccessSourceRamTrace ScalarAccessBoardControls ScalarAccessBoardBoundary
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile ScalarAccessBoardPostlude
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessDirectTranslationCache ScalarAccessUpdateMip SailBoardInputs ScalarAccessLoadState
  ScalarAccessBoardClintMacroSchedule ScalarAccessBoardTranslationProfile.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_routed_written_retirement_with_drain_finish `{FloatOps}
    sys routed h s step_no pending txns ram_final final trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let retire := set_sbuf pending [] in
  let post := scalar_source_board_ram routed ram_final in
  let sys_final := scalar_source_board_tick (scalar_source_board retire post (sys_ram post)) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  sys_harts routed = sys_harts sys ->
  sys_rom routed = sys_rom sys ->
  hart_wait retire = false ->
  board_hart_step board 0%nat sys h (HBus txns) pending ->
  bus_txns_step (bus_route_step board (MasterHart 0)) txns sys routed ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    (scalar_drain_txns (hart_sbuf pending)) (sys_ram routed) ram_final ->
  R_hart retire final ->
  R_scalar_direct_translation_cache (hart_tlb retire) final ->
  scalar_mip_software_frame (hart_csr retire) final ->
  scalar_board_controls_preserved s final ->
  R_sail_board_devices sys_final final ->
  R_sail_reservation (hart_reservation retire) final ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0 ->
  sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
    s mem false final (mkSailPhysicalMemory (sys_rom sys) (sys_ram post)) trace ->
  scalar_board_clocked_macro_execution board step_no sys h s sys_final retire final /\
  R_scalar_exact_board_boundary 0x80000000 sys_final retire final.
Proof.
  intros board cfg mem retire post sys_final Hboundary Hharts Hrom Hwait Hstep Hbus Hdrain Hrelated Hfinal_cache
    Hfinal_mip Hfinal_controls Hdevices Hreservation_final Hmhartid_final Hrun.
  destruct Hboundary as [Hsingle Hhart0 Hempty Hrel Hdev Hinitial_cache Hcontrols
    Hsoftware Hwaiting Hreservation Hzero Hmisa Hmhartid].
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys_final).
  { set (sys_pending := scalar_source_board pending routed (sys_ram routed)).
    eapply rt_trans with (y := sys_pending).
    - apply rt_step. unfold sys_pending, scalar_source_board.
      eapply Sys_HartBus with (hid := 0%nat) (sys1 := routed); eassumption.
    - eapply rt_trans with (y := scalar_source_board retire post ram_final).
      + assert (Hdrain_schedule : clos_refl_trans SysState
          (fun before after => sys_step board before EvSilent after) sys_pending
          (scalar_source_board retire sys_pending ram_final)).
        { apply scalar_exact_board_store_buffer_schedule with (entries := hart_sbuf pending).
          - intros hid Hhid.
            change (<[0%nat := pending]> (sys_harts routed) !! hid = None).
            rewrite lookup_insert_ne by congruence. rewrite Hharts. now apply Hsingle.
          - change (<[0%nat := pending]> (sys_harts routed) !! 0%nat = Some pending).
            apply lookup_insert_eq.
          - reflexivity.
          - exact Hdrain. }
        unfold post, sys_pending, scalar_source_board_ram, scalar_source_board in *.
        simpl in Hdrain_schedule |- *. now rewrite insert_insert in Hdrain_schedule.
      + apply rt_step. apply Sys_ClintTick. }
  pose proof (R_hart_sbuf_nil _ _ Hrelated) as Hfinal_empty.
  split.
  - apply scalar_board_clocked_macro_from_controls; [|exact Hfinal_controls].
    constructor.
    + exact Hschedule.
    + exists false, trace.
      change (sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
        s mem false final (mkSailPhysicalMemory (sys_rom post) (sys_ram post)) trace).
      change (sys_rom post) with (sys_rom routed). now rewrite Hrom.
    + intro Hbroad. constructor; try assumption; try reflexivity.
      all: try (intros hid Hhid; change (<[0%nat := retire]> (sys_harts routed) !! hid = None);
        rewrite Hharts, lookup_insert_ne by congruence; now apply Hsingle).
      all: try (change (<[0%nat := retire]> (sys_harts routed) !! 0%nat = Some retire); apply lookup_insert_eq).
      exact (scalar_board_sv39_controls_frame s final Hfinal_controls (scalar_boundary_controls _ _ _ Hbroad)).
  - assert (Hwait_final : R_wfi_boundary retire final) by now apply R_wfi_boundary_active.
    constructor; try assumption.
    + intros hid Hhid.
      change (<[0%nat := retire]> (sys_harts routed) !! hid = None).
      rewrite Hharts, lookup_insert_ne by congruence. now apply Hsingle.
    + change (<[0%nat := retire]> (sys_harts routed) !! 0%nat = Some retire). apply lookup_insert_eq.
    + eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
      intros r Hin. apply Hfinal_controls.
      unfold scalar_exact_board_sv39_control_registers in Hin.
      unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto.
    + exact (scalar_board_clock_filters_preserved s final Hfinal_controls Hzero).
    + exact (scalar_board_silent_schedule_preserves_misa board sys sys_final Hschedule Hmisa).
Qed.


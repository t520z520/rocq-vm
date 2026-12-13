(** * Realize the exact source board endpoint from a reflected LOAD *)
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

Theorem scalar_exact_board_load_finish_from_reflection `{FloatOps}
    sys h s step_no fetched translated rd value tlb ic fetch_txns data_txns final trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let retire := retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd value)
    (bv_add_Z (hart_pc h) 4) in
  let sys_final := scalar_source_board_tick (scalar_source_board retire sys (sys_ram sys)) in
  let s_irq := sail_mip_before_callback s in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  scalar_mip_software_frame (hart_csr h) s_irq ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state s_irq)) ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated =
    ST.register_lookup r (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4))) ->
  Forall scalar_ram_load_store_success (fetch_txns ++ data_txns) ->
  hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
    (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h (sys_ram sys)
    (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retire (sys_ram sys) ->
  R_hart retire final ->
  R_scalar_direct_translation_cache tlb final ->
  final = tick_clock_state (successful_try_step_state (sail_xwrite translated rd value)) ->
  sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
    s mem false final mem trace ->
  scalar_board_clocked_macro_execution board step_no sys h s sys_final retire final /\
  R_scalar_exact_board_boundary 0x80000000 sys_final retire final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg mem retire sys_final s_irq Hboundary Hwait Hmip Hfetch Htranslate Hsafe Hsource
    Hrelated Hcache Hend Hrun.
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
  assert (Hfinal_tlb : hart_tlb retire = tlb).
  { unfold retire, retire_to, write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hfinal_csr : hart_csr retire = bump_counters true (hart_csr h)).
  { unfold retire, retire_to, write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb retire) final)
    by now rewrite Hfinal_tlb.
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr retire) final).
  { rewrite Hfinal_csr, Hend.
    exact (scalar_ram_load_preserves_software_mip (hart_csr h) s_irq fetched translated rd value
      Hmip Hfetch Htranslate). }
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { rewrite Hend. exact (scalar_board_load_preserves_controls s fetched translated rd value Hfetch Htranslate). }
  assert (Hdevices : R_sail_board_devices sys_final final).
  { rewrite Hend. apply (scalar_successful_postlude_ticks_board_devices sys).
    apply scalar_ram_load_wb_preserves_board_devices.
    exact (scalar_fetch_data_preserves_board_devices sys s fetched translated Hfetch Htranslate Hdev). }
  pose proof (R_hart_sbuf_nil _ _ Hrelated) as Hfinal_empty.
  split.
  - apply scalar_board_clocked_macro_from_controls; [|exact Hfinal_controls].
    eapply (scalar_board_macro_execution_from_ram_postlude board step_no sys h s retire final
      (sys_ram sys) trace); eassumption.
  - split; [|exact Hfinal_controls].
    assert (Hwait_final : R_wfi_boundary retire final).
    { apply R_wfi_boundary_active. unfold retire, retire_to, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); exact Hwait. }
    assert (Hreservation_final : R_sail_reservation (hart_reservation retire) final).
    { assert (Hkept : hart_reservation retire = hart_reservation h).
      { unfold retire, retire_to, write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
      unfold R_sail_reservation in *. rewrite Hkept, Hend.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate).
      now rewrite (scalar_board_data_register_frame s fetched translated sail_reservation_addr_reg
        Hfetch Htranslate) by (reflexivity || discriminate). }
    assert (Hmhartid_final : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
    { rewrite Hend, tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia).
      now rewrite (scalar_board_data_register_frame s fetched translated (ST.R_bitvector_64 ST.mhartid)
        Hfetch Htranslate) by (reflexivity || discriminate). }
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

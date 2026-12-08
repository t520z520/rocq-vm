(** * Paired architectural endpoints for a scheduled Supervisor WFI exit *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro MacroSchedule SailRunDeterminism
  ClockBridge BoundaryOutcomeAgreement SeqMacroOutcome SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs HartStateEquiv MachineRegisterEquiv WfiBoundary SailIrqUpdate
  IrqEquivTimerProfile IrqEquivUpdateFull TrapEquivEntry TrapEquivSupervisor EcallEbreakEquiv WfiEquivWake
  ScalarAccessBoardExactPmaBoundary ScalarAccessUpdateMip ScalarAccessPmaRangeComposition
  ScalarAccessWfiWakeDecision ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessOrdinaryTrapHandler ScalarAccessExactBoardWfiForcedTrapLabelAgreement
  ScalarAccessWfiForcedTrapEndpointDevices ScalarAccessBoardWfiExitMacro WfiEquiv_WakeMacro
  ScalarAccessBoardClockSchedule ScalarAccessBoardControls ScalarAccessSourceBoardMacro FenceEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.


Import ListNotations.

Theorem scalar_exact_board_scheduled_wfi_trap_macro_agrees_with_devices `{FloatOps} sys h s step_no :
  let board := sail_rva20s64_board_config 0x80000000 in
  let i := sail_board_macro_input 0x80000000 sys step_no true in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let effects := sail_scalar_physical_effects board in
  let cause := exception_code ExcIllegalInstr in
  let tval := Z_to_bv 64 0x10500073 in
  let vector :=
    if bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s) (Z.to_N cause)
    then ST.register_lookup sail_stvec_reg s else ST.register_lookup sail_mtvec_reg s in
  let delegated := bv_bit (csr_medeleg (hart_csr h)) (Z.to_N cause) in
  let source_vector := if delegated then csr_stvec (hart_csr h) else csr_mtvec (hart_csr h) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let body := sail_wake_active_state sampled in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = true ->
  hart_priv h = PrivS ->
  bv_bit (csr_mstatus (hart_csr h)) mstatus_TW_bit = true ->
  pending_interrupts (hart_csr h) (derive_irqs board sys 0) (input_mtime i) = Z_to_bv 64 0 ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  (delegated = false -> bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
    bv_bit (csr_mstatus (hart_csr h)) 38 = false) ->
  (bv_extract 0 2 source_vector = Z_to_bv 2 0 \/ bv_extract 0 2 source_vector = Z_to_bv 2 1) ->
  hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
    (input_hart_irqs i) (input_mtime i) (bus_route_step board (MasterHart 0))
    h sys (mkHartMacroObservation (HTrap false cause tval) []) (apply_trap h false cause tval) sys /\
  (exists final trace,
    sail_macro_step effects step_no true (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome effects step_no true s mem false trace (HTrap false cause tval) /\
    R_hart (apply_trap h false cause tval) final /\
    scalar_board_controls_preserved s final /\
    ST.register_lookup sail_tlb_reg final = ST.register_lookup sail_tlb_reg s /\
    R_sail_board_devices (scalar_source_board_tick sys) final) /\
  scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  intros board i mem effects cause tval vector delegated source_vector sampled body
    Hboundary Hwait Hpriv Htw Hidle Hepc Hstatus Hmachine Hmode.
  assert (Hclock : Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) body)
    (if delegated then ST.Supervisor else ST.Machine) = ('b"0")).
  { unfold body, sail_wake_active_state. rewrite register_lookup_set_other by reflexivity.
    exact (proj1 (scalar_board_clock_bits_after_sampling s
      (if delegated then ST.Supervisor else ST.Machine)
      (scalar_exact_boundary_clock _ _ _ _ Hboundary))). }
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (R_hart_machine_csrs _ _ Hhart) as Hmachine_csrs.
  pose proof (R_hart_supervisor_csrs _ _ Hhart) as Hsupervisor_csrs.
  pose proof (R_hart_no_trigger_index _ _ Hhart) as Htrigger.
  set (dest := trap_vector_pc source_vector false cause).
  assert (Hvector : Sail.tvec_addr vector (Z_to_bv 64 cause) = Some dest).
  { assert (Hequal : vector = source_vector).
    { unfold vector, source_vector, delegated.
      rewrite (R_mc_medeleg _ _ Hmachine_csrs).
      change ((if delegated then ST.register_lookup sail_stvec_reg s
                else ST.register_lookup sail_mtvec_reg s) =
              (if delegated then csr_stvec (hart_csr h) else csr_mtvec (hart_csr h))).
      destruct delegated;
        [exact (R_sc_stvec _ _ Hsupervisor_csrs)|exact (R_mc_mtvec _ _ Hmachine_csrs)]. }
    rewrite Hequal. unfold dest.
    destruct Hmode as [Hdirect|Hvectored].
    - apply tvec_addr_sync_direct_agrees.
      rewrite TrapEquivEntry.get_Mtvec_Mode_extract. exact Hdirect.
    - apply tvec_addr_sync_vectored_agrees.
      + rewrite TrapEquivEntry.get_Mtvec_Mode_extract. exact Hvectored.
      + reflexivity. }
  destruct (scalar_exact_board_scheduled_wfi_trap_label_agrees sys h s step_no dest
    Hboundary Hwait Hpriv Htw Hidle Htrigger Hvector)
    as (_ & (final & trace & Hrun & Hlabel) & Hsafe).
  split.
  { exact (scalar_board_forced_wfi_exit_macro 0x80000000 sys step_no h
      Hwait Hpriv Htw Hidle (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary)). }
  split; [|exact Hsafe].
  destruct (scalar_exact_boundary_wait _ _ _ _ Hboundary Hwait)
    as (info & Hwaiting & Hraw & _).
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite (scalar_exact_board_boundary_misa _ _ _ _ Hboundary); reflexivity).
  assert (HTW : @eq_vec 1 (Sail._get_Mstatus_TW (ST.register_lookup sail_mstatus_reg_wake s)) ('b"1") = true).
  { unfold sail_mstatus_reg_wake.
    exact (eq_trans (sail_mstatus_TW_agrees _ _ (R_hart_machine_csrs _ _ Hhart)) Htw). }
  set (s_irq := sail_mip_before_callback s).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no true h s mem
    Hhart HS (scalar_exact_boundary_devices _ _ _ _ Hboundary)
    (scalar_exact_boundary_software_mip _ _ _ _ Hboundary))
    as (ti & Hupdate & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. exact HS. }
  destruct (sail_wfi_sampled_should_wake_matches_pending reject_effects h s_irq
    (input_hart_irqs i) (input_mtime i) Hirq_rel HS_irq Hmip Hmask) as (tw & Hwake).
  assert (Hidle_scheduled :
    pending_interrupts (hart_csr h) (input_hart_irqs i) (input_mtime i) = Z_to_bv 64 0)
    by exact Hidle.
  rewrite bool_decide_false in Hwake by congruence.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hwake) as Hwake_physical.
  destruct (scalar_forced_wfi_supervisor_trap_endpoint_with_devices 0x80000000 i h s mem s_irq
    info ti tw dest eq_refl eq_refl Hirq_rel Hpriv HS Hwaiting HTW Htrigger Hvector
    Hupdate Hwake_physical Hepc Hstatus Hmachine Hmode Hclock)
    as (other & other_trace & Hother & Hendpoint & Hcontrols & Htlb & Hdevices).
  pose proof (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hother) as (_ & Hstate & _).
  pose proof (f_equal fst Hstate) as Hsame. cbn in Hsame. subst other.
  rewrite Hraw in Hendpoint.
  exists final, trace.
  split; [exact Hrun|]. split; [exact Hlabel|]. split; [exact Hendpoint|].
  split; [exact Hcontrols|]. split; [exact Htlb|].
  apply Hdevices. exact (scalar_exact_boundary_devices _ _ _ _ Hboundary).
Qed.

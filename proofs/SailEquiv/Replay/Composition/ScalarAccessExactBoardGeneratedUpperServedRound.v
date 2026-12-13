(** Match an actual generated LUI/AUIPC retirement and its routed source event. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart FloatOps Decode Ast.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv RamChunks XRegBridge IrqEquivTimerProfile PmpEquiv Sv39EquivPmpScan
  MemComposition ScalarAccessPointerMask ScalarAccessPaging ScalarMstatusModePreservation
  ScalarAccessBoardScalarSetup ScalarAccessAlignedRange
  ScalarAccessUpdateMip SailBoardInputs IrqEquivUpdateFull
  FenceEquiv ICacheBoundary ScalarAccessTranslatedAlignment ScalarAccessSourceTranslation
  ScalarAccessBoardSourceWalk ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessBoardControls ScalarAccessBoardSoftwareMip ScalarAccessBoardTranslationProfile
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardMisaProfile ScalarAccessBoardClockMisaProfile ScalarAccessBoardReservationProfile
  ScalarAccessBoardPostlude ScalarAccessLoadState TryStepSuccess PrivEquiv_MretSretMacro
  LrScEquiv WfiBoundary ScalarPagingProfilePreservation SatpModePreservation Sv39EquivWalkBody.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaIntWrite
  ScalarAccessBoardIntWrite ScalarAccessExactBoardBranchUpperRoutedApertureClassify.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaActualBaseFetchMatchLean
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardSourceFetchTotal
  ScalarAccessSourceFetchICacheDeterminism ScalarAccessSourceEmptyBufferMacro
  MacroSchedule SailMacroOutcome SailRunDeterminism SailMacroTickResult
  ScalarAccessBoardExactPmaFetchFaultSchedule DecodeEquiv_Upper ExecEquiv_Upper
  UpperBranchComposition RvcBaseHalfwordFamilies.

Import ListNotations.
Open Scope Z_scope.

Section UpperServedRound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_generated_upper_served_round
    i sys sysbody h s waiting final final_mem trace
    (op : ST.uop) (imm : bv 20) (rd : reg_id) fetched t_fetch event_txns source_boundary :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  sail_run handle (Sail.fetch tt)
    (sample_retirement_state (sail_mip_before_callback s), memory sys)
    (ST.F_Base (encode_upper op imm rd)) (fetched, memory sys) t_fetch ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (memory sys) waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle (input_step_no i) false s
    (memory sys) waiting trace HRetired ->
  hart_sbuf h = [] ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h (HRetired, HBus event_txns) source_boundary ->
  bus_txns_step route event_txns sys sysbody ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) event_txns ->
  exists sys1,
    waiting = false /\ final_mem = memory sys1 /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s waiting
      sys1 source_boundary final trace (mkHartMacroObservation HRetired event_txns).
Proof.
  intros (Hreach & Hcoherent & Hboundary) Hwait Hexit Htick
    Hgenerated Hrun Hobserved Hempty Hstep Hroute Haperture.
  pose proof (sail_macro_step_preserves_policy_at_result
    handle (input_step_no i) (input_exit_wait i) (input_tick i) (fun _ => true)
    s (memory sys) waiting final final_mem trace (Htick waiting) Hrun) as Hnormalized.
  rewrite Hexit in Hnormalized.
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace Hboundary Hwait Hnormalized Hobserved) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s
    Hreach Hboundary) as (Hpaging & Hsatp & Hstatus & Hlegal & Hpc & _).
  destruct (scalar_exact_board_actual_base_fetch_match_lean sys h s
    (encode_upper op imm rd) fetched t_fetch
    Hboundary Hpaging Hsatp Hlegal Hcoherent Hpc Hgenerated)
    as (fetch_txns & tlb & ic & Hmatch & Hfetch_ok & Hic).
  pose proof Hmatch as (Hfetch & Hfetch_bus & _).
  rewrite vm_decode_upper in Hfetch.
  change (fetch_instr_direct cfg h fetch_txns
    (FetchOk 4 (encode_upper op imm rd)
      (Some (vm_upper op rd (upper_imm imm))) tlb ic)) in Hfetch.
  change (bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys)) in Hfetch_bus.
  assert (Hupper_insn : vm_upper op rd (upper_imm imm) =
    (if match op with ST.AUIPC => true | ST.LUI => false end
     then I_AUIPC rd (upper_imm imm) else I_LUI rd (upper_imm imm))).
  { destruct op; reflexivity. }
  assert (Hfetch_classifier := Hfetch).
  rewrite Hupper_insn in Hfetch_classifier.
  assert (Hrange : forall pa,
    pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 0x80000000 pa W2 = true).
  { intros pa Hallow.
    exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
      0x80000000 0 pa W2 ltac:(lia)) Hallow). }
  destruct (scalar_exact_board_upper_routed_aperture_classified cfg
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) h sys sysbody
    fetch_txns event_txns 4 (encode_upper op imm rd) rd (upper_imm imm)
    (match op with ST.AUIPC => true | ST.LUI => false end) tlb ic source_boundary
    Hrange Hcoherent Hfetch_classifier Hfetch_bus Hstep Haperture Hroute)
    as (actual_ic & Hactual_fetch & Hactual_bus & Hbody_frame & Hsource).
  rewrite <- Hupper_insn in Hactual_fetch.
  pose proof Hfetch as Hfetch_decode.
  rewrite <- vm_decode_upper in Hfetch_decode, Hactual_fetch.
  pose proof (scalar_source_coherent_base_fetch_icache_deterministic cfg h
    0x80000000 0x80000000 (sys_ram sys)
    event_txns (encode_upper op imm rd) tlb actual_ic
    fetch_txns (encode_upper op imm rd) tlb ic (sys_ram sys) (sys_ram sys)
    Hrange Hcoherent Hactual_fetch Hfetch_decode Hactual_bus Hfetch_bus) as ->.
  destruct Hmatch as (_ & _ & _ & Hgen & _ & Hcache & Hframe).
  set (raw := encode_upper op imm rd).
  set (sail_insn := ST.UTYPE (imm, ST.Regidx rd, op)).
  set (fetch_result := ST.F_Base raw).
  set (value := upper_result h imm op).
  set (hread := set_icache (set_tlb h tlb) ic).
  assert (Hsail_decode : forall ps,
      ST.register_lookup sail_r_misa ps = ST.register_lookup sail_r_misa s ->
      exists t, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        ps sail_insn ps t).
  { intros ps _. unfold raw, sail_insn. rewrite sail_decode_upper.
    exists []. constructor. }
  destruct (scalar_exact_board_int_write_from_fetch_with_controls
    0x80000000 sys h s (input_step_no i) 4 raw
    (vm_upper op rd (upper_imm imm))
    sail_insn fetch_result rd value tlb ic fetch_txns Hboundary Hwait Hnone
    (fun Hrel Hcache0 Hcontrols Hmisa =>
      conj Hfetch (conj Hfetch_bus
        (ex_intro _ fetched (ex_intro _ t_fetch (conj Hgen (conj Hcache Hframe))))) )
    (fun sampled fetched0 result td tf te Hframe0 Hmisa Hlanding Hdispatch Hfetch0 Hexec =>
      scalar_sail_base_write_active board (memory sys) s sampled fetched0 result
        (input_step_no i) raw sail_insn td tf te Hsail_decode Hmisa Hlanding
        Hdispatch Hfetch0 Hexec)
    (fun body Hr => execute_upper_exact reject_effects hread body imm rd op
      (R_hart_pc _ _ Hr) (R_hart_xregs _ _ Hr))
    ltac:(intros Hf; destruct op;
      [ exact (@StepUsing_UpperImm _ translate_addr_direct (HartOutcome * HartEvent)%type
          (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
          (clint_mtime (sys_clint sys)) h fetch_txns 4 raw tlb ic rd
          (upper_imm imm) false Hwait Hnone Hf)
      | exact (@StepUsing_UpperImm _ translate_addr_direct (HartOutcome * HartEvent)%type
          (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
          (clint_mtime (sys_clint sys)) h fetch_txns 4 raw tlb ic rd
          (upper_imm imm) true Hwait Hnone Hf)])
    Hfetch_ok)
    as (expected & expected_trace & Hcandidate & Hmacro & Hobserved_candidate & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hnormalized Hmacro) as (Hwaiting & Hfinal & Hfinal_mem & Htraceeq).
  subst waiting final final_mem trace.
  assert (Hfinal_empty : hart_sbuf source_boundary = []).
  { rewrite Hsource. unfold retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hempty. }
  assert (Hsame_buffer : set_sbuf source_boundary [] = source_boundary).
  { destruct source_boundary. cbn in Hfinal_empty. now rewrite Hfinal_empty. }
  cbv zeta iota in Hclock, Hnext.
  let clock_type := type of Hclock in
  lazymatch clock_type with
  | scalar_board_clocked_macro_execution _ _ _ _ _ _ (set_sbuf ?retired []) _ =>
      assert (Hretired : source_boundary = retired)
        by (rewrite Hsource; destruct op; reflexivity);
      rewrite <- Hretired, Hsame_buffer in Hclock, Hnext
  end.
  exists (scalar_source_board_tick (scalar_source_board source_boundary sys (sys_ram sys))).
  split; [reflexivity|]. split; [reflexivity|].
  constructor.
  - eapply (scalar_source_empty_buffer_bus_macro ram_bus); eassumption.
  - now rewrite Hexit.
  - exact Hclock.
  - split.
    + eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hschedule _ _] _].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
    + split; [|exact Hnext].
      rewrite Hsource.
      unfold retire_to, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); exact Hic.
  - exact Hcontrols.
Qed.

End UpperServedRound.

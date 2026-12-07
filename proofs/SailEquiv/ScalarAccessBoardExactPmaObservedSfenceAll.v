(** * Replay actual SFENCE.VMA x0,x0 retirement and illegal-instruction outcomes *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import MachineWord Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome SailPhysicalBus
  SailScalarPhysicalBus SailBoardInputs SailPostlude MacroSchedule HartStateEquiv
  ClockBridge PCBridge TrapEquivProjection SailIrqUpdate IrqEquivUpdateFull ICacheBoundary
  FenceEquiv EcallEbreakEquiv_CDecode IrqEquivTimerProfile Sv39EquivSfenceExec
  ScalarAccessActiveFetchInstructionBits
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaObservedTrapFetchMatch
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaIllegal ScalarAccessOrdinaryTrapHandler ScalarAccessOrdinaryTrapState
  ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessSourceBoardMacro ScalarAccessBoardSfenceAll ScalarAccessBoardSfenceSelected
  ScalarAccessBoardExactPmaSfence ScalarAccessBoardExactPmaSfenceSelectedReplay
  ScalarAccessBoardExactPmaSfenceAllDecode ScalarAccessBoardExactPmaObservedDeniedSfence.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Local Definition sfence_all_tval := zext64 scalar_sfence_all_word.
Local Definition sfence_all_outcome (retired : bool) :=
  if retired then HRetired else HTrap false (exception_code ExcIllegalInstr) sfence_all_tval.
Local Definition sfence_all_result (retired : bool) :=
  if retired then ST.Retire_Success tt else ST.Illegal_Instruction tt.

Local Lemma scalar_sfence_permission_partition h : scalar_sfence_allowed h \/ scalar_source_sfence_denied h.
Proof.
  unfold scalar_sfence_allowed, scalar_source_sfence_denied.
  destruct (hart_priv h).
  - right. now left.
  - destruct (bv_bit (csr_mstatus (hart_csr h)) mstatus_TVM_bit).
    + right. right. now split.
    + left. right. now split.
  - left. now left.
Qed.

Local Lemma scalar_observed_sfence_all_matched_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info retired :
  let mem := board_memory sys in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  ST.instr_info_compressed info = false ->
  ST.instr_info_instbits info = scalar_sfence_all_word ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (sfence_all_result retired, info))) ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (sfence_all_outcome retired) ->
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists txns tlb ic fetched tf,
    scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
      (FetchOk 4 scalar_sfence_all_word (Some scalar_sfence_all_source) tlb ic)
      (ST.F_Base scalar_sfence_all_word) tlb fetched tf /\
    Forall scalar_ram_load_store_success txns.
Proof.
  intros mem initial sampled Hinvariant Hactual Hcompressed Hbits Htyped Hlabel.
  pose proof Hinvariant as (_ & _ & Hboundary).
  destruct retired.
  - destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches initial_ram disk sectors
      sys h s step_no waiting final final_mem trace info scalar_sfence_all_word
      Hinvariant Hactual Hlabel Htyped Hcompressed Hbits)
      as (Hwait & txns & tlb & ic & fetched & tf & Hmatching & Htrace).
    pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final final_mem trace
      Hboundary Hwait Hactual Hlabel) as Hnone.
    rewrite scalar_sfence_all_decode_source in Hmatching.
    split; [exact Hwait|]. split; [exact Hnone|].
    exists txns, tlb, ic, fetched, tf. exact (conj Hmatching Htrace).
  - destruct (scalar_exact_board_reachable_observed_sync_trap_fetch_matches initial_ram disk sectors
      sys h s step_no waiting final final_mem trace (exception_code ExcIllegalInstr) sfence_all_tval
      Hinvariant Hactual Hlabel)
      as (Hwait & observed & executed & ti & td & ta & txns & source & result & tlb & fetched & tf
        & _ & _ & Hdispatch & Hrun & Hobserved & _ & Htrace & Hmatching).
    pose proof (sail_macro_observation_unique handle step_no false (fun _ => true)
      _ s mem waiting final final_mem trace waiting final final_mem trace Hactual Hactual
      _ _ Hobserved Htyped) as Hselected.
    assert (Hstep : observed = ST.Step_Execute (ST.Illegal_Instruction tt, info))
      by exact (f_equal smo_raw_step Hselected).
    subst observed.
    pose proof Hmatching as (_ & _ & Hagree & Hfetch & _).
    pose proof (sail_scalar_run_hart_active_fetch_origin board step_no sampled mem fetched mem
      result td tf executed ta (ST.Step_Execute (ST.Illegal_Instruction tt, info))
      Hdispatch Hfetch Hrun Hcompressed) as Hbase.
    rewrite Hbits in Hbase. subst result.
    assert (Hexact : exists ic, source = FetchOk 4 scalar_sfence_all_word (decode32 scalar_sfence_all_word) tlb ic).
    { inversion Hagree; subst. eauto. }
    destruct Hexact as [ic ->]. rewrite scalar_sfence_all_decode_source in Hmatching.
    pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
      sys h s Hboundary ltac:(now exists td)) as Hnone.
    split; [exact Hwait|]. split; [exact Hnone|].
    exists txns, tlb, ic, fetched, tf. exact (conj Hmatching Htrace).
Qed.

Definition scalar_exact_board_observed_sfence_all_input i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info retired,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (sfence_all_result retired, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = scalar_sfence_all_word.

Theorem scalar_exact_board_observed_sfence_all_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_sfence_all_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & retired & Htyped & Hcompressed & Hbits).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  assert (Hlabel : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) waiting trace (sfence_all_outcome retired)).
  { unfold sail_macro_observes_hart_outcome.
    change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
    rewrite Hactive.
    exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (sfence_all_result retired, info))).
    split; [exact Htyped|]. destruct retired; [reflexivity|].
    change (Some (sail_exception_outcome (Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
      (Sail.zero_extend' 64 (ST.instr_info_instbits info)))) = Some (sfence_all_outcome false)).
    rewrite Hbits; exact (f_equal (@Some HartOutcome)
      (eq_trans (f_equal sail_exception_outcome (scalar_illegal_instr_exception_context scalar_sfence_all_word))
        (scalar_address_exception_outcome ExcIllegalInstr (ST.E_Illegal_Instr tt) sfence_all_tval
          ScalarIllegalInstr))). }
  destruct (scalar_observed_sfence_all_matched_fetch initial_ram disk sectors sys h s (input_step_no i)
    waiting final final_mem trace info retired Hinvariant Hrun Hcompressed Hbits
    ltac:(now rewrite Hactive) Hlabel)
    as (Hwait & Hnone & txns & tlb & ic & fetched & tf & Hmatching & Htrace).
  destruct Hinvariant as (Hreach & Hcache & Hboundary).
  pose proof Hmatching as (Hfetch_source & Hbus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 scalar_sfence_all_word (Some scalar_sfence_all_source)
    tlb ic (sys_ram sys) ltac:(lia) Hcache Hfetch_source Hbus) as [Hicache _].
  assert (Hinvariant_from_frame : forall sys' h',
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final ->
    R_scalar_exact_board_boundary 0x80000000 sys' h' final ->
    icache_byte_matches_ram (sys_ram sys') (hart_icache h') ->
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final).
  { intros sys' h' Hclock Hboundary' Hicache'. split.
    - eapply rt_trans; [exact Hreach|]. apply scalar_exact_board_silent_steps_reachable.
      exact (scalar_macro_execution_schedule _ _ _ _ _ _ _ _
        (scalar_clocked_macro_execution _ _ _ _ _ _ _ _ Hclock)).
    - exact (conj Hicache' Hboundary'). }
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa; reflexivity).
  destruct (scalar_exact_board_sfence_all_decoded_from_misa s HS)
    as (_ & decoder & tdecode & Hmisa_decoder & Hdecode & Hreads).
  assert (Hdecode_on_misa : forall sd,
    ST.register_lookup sail_r_misa sd = ST.register_lookup sail_r_misa s ->
    exists decode_trace, sail_run (with_registers reject_effects) (Sail.ext_decode scalar_sfence_all_word)
      sd (scalar_sfence_selected_sail scalar_sfence_all_zero scalar_sfence_all_zero) sd decode_trace).
  { intros sd Hsame. exists tdecode.
    eapply replay_register_reads; [exact Hdecode|].
    eapply Forall_impl; [|exact Hreads].
    intros [T event answer] Hevent.
    destruct event; cbn [scalar_sfence_decoder_read read_event_agrees] in *; try contradiction.
    now rewrite Hevent, Hmisa_decoder, Hsame. }
  destruct (scalar_sfence_permission_partition h) as [Hallowed | Hbad].
  - destruct (scalar_exact_board_sfence_selected_from_fetch_with_controls 0x80000000 sys h s
      (input_step_no i) scalar_sfence_all_word scalar_sfence_all_zero scalar_sfence_all_zero
      tlb ic txns Hboundary Hwait Hnone Hallowed
      ltac:(intros addr Hselector; change (None = Some addr) in Hselector; discriminate)
      Hdecode_on_misa
      (conj Hfetch_source (conj Hbus (ex_intro _ fetched (ex_intro _ tf
        (conj Hfetch (conj Hfetched_cache Hframe)))))) Htrace)
      as (expected & expected_trace & Hsource & Hrun' & Hlabel' & Hclock & Hboundary' & Hcontrols).
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hrun')
      as (Hwaiting & Hend & Hmem & Htrace_eq).
    subst waiting expected expected_trace.
    assert (Hretire : retired = true).
    { destruct retired; [reflexivity|]. exfalso.
      pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hlabel Hlabel') as Heq.
      discriminate Heq. }
    subst retired.
    set (filtered := sfence_vma_filter (sfence_va_selector h scalar_sfence_all_zero)
      (sfence_asid_selector h scalar_sfence_all_zero) tlb).
    set (h' := set_sbuf (retire_to (set_icache (set_tlb h filtered) ic) (bv_add_Z (hart_pc h) 4)) []).
    exists (scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))), h',
      (mkHartMacroObservation HRetired txns).
    split; [exact Hmem|]. constructor.
    + exact Hsource.
    + change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s (board_memory sys) false trace HRetired). now rewrite Hexit.
    + exact Hclock.
    + eapply Hinvariant_from_frame; [exact Hclock|exact Hboundary'|].
      exact Hicache.
    + exact Hcontrols.
  - destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
      as (_ & _ & _ & _ & _ & Hepc & Hsd & Hmachine & Hvec & _).
    destruct (scalar_exact_board_illegal_from_matched_fetch_with_controls sys h s (input_step_no i)
      4 scalar_sfence_all_word (Some scalar_sfence_all_source)
      (ST.F_Base scalar_sfence_all_word) txns tlb ic fetched tf Hboundary Hwait Hnone Hmatching
      ltac:(intros td Hbody Hmisa_fetched Hlanding Hdispatch Hcanonical;
        exact (ScalarAccessBoardExactPmaObservedDeniedSfence.scalar_denied_sfence_active
          board (board_memory sys) (set_icache (set_tlb h tlb) ic)
          (sample_retirement_state (sail_mip_before_callback s)) fetched (input_step_no i)
          scalar_sfence_all_word scalar_sfence_all_zero scalar_sfence_all_zero td tf Hbody Hbad Hlanding
          (Hdecode_on_misa fetched (eq_trans Hmisa_fetched (eq_sym Hmisa))) Hdispatch Hcanonical))
      ltac:(intro Hf; eapply StepUsing_SFenceVMAFault; eassumption)
      Htrace Hepc Hsd (fun _ => Hmachine) (Hvec (exception_code ExcIllegalInstr)))
      as (expected & expected_trace & Hsource & Hrun' & Hlabel' & Hclock & Hboundary' & Hcontrols).
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hrun')
      as (Hwaiting & Hend & Hmem & Htrace_eq).
    subst waiting expected expected_trace.
    assert (Hillegal : retired = false).
    { destruct retired; [|reflexivity]. exfalso.
      pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hlabel Hlabel') as Heq.
      discriminate Heq. }
    subst retired.
    set (htrap := apply_trap (set_icache (set_tlb h tlb) ic) false
      (exception_code ExcIllegalInstr) sfence_all_tval).
    exists (scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))), htrap,
      (mkHartMacroObservation (sfence_all_outcome false) txns).
    split; [exact Hmem|]. constructor.
    + exact Hsource.
    + change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s (board_memory sys) false trace (sfence_all_outcome false)). now rewrite Hexit.
    + exact Hclock.
    + eapply Hinvariant_from_frame; [exact Hclock|exact Hboundary'|].
      change (icache_byte_matches_ram (sys_ram sys)
        (hart_icache (apply_trap (set_icache (set_tlb h tlb) ic) false
          (exception_code ExcIllegalInstr) sfence_all_tval))).
      unfold apply_trap, take_trap. cbn beta zeta. destruct (_ && _); exact Hicache.
    + exact Hcontrols.
Qed.

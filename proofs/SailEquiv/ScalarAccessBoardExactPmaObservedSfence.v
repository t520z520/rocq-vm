(** * Replay a typed selected SFENCE.VMA retirement and its cache effects *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  HartStateEquiv XRegBridge IrqEquivTimerProfile EcallEbreakEquiv_CDecode
  Sv39EquivSfenceExec ScalarAccessBoardSfenceSelected
  ScalarAccessSourceBoardMacro ScalarAccessBoardControls ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardClockSchedule ScalarAccessBoardMachinePmmFramedChain ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaSfence ScalarAccessBoardExactPmaSfenceSelectedReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMixedPendingInterruptReplay
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaMixedCompressedOutcomeReplay.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_reachable_observed_sfence_selected_round `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info rs1 rs2 :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let raw := ST.instr_info_instbits info in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  scalar_exact_board_sfence_permitted s ->
  scalar_exact_board_sfence_decoded s raw rs1 rs2 ->
  (bv_unsigned rs1 <> 0 -> sv39_va_canonical (sail_xread s rs1) = true) ->
  waiting = false /\
  exists fetch_txns tlb ic,
    let filtered := sfence_vma_filter (sfence_va_selector h rs1) (sfence_asid_selector h rs2) tlb in
    let h' := set_sbuf (retire_to (set_icache (set_tlb h filtered) ic) (bv_add_Z (hart_pc h) 4)) [] in
    let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired fetch_txns) h' (sys_ram sys) /\
    hart_tlb h' = filtered /\
    R_scalar_direct_translation_cache filtered final /\
    hart_icache h' = ic /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' final /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys' /\ scalar_board_controls_preserved s final.
Proof.
  intros initial raw Hboundary Hactual Hretired Htyped Hcompressed Hperm Hdecoders Hva_canonical.
  pose proof Hboundary as ((Hreach & Hcoherent & Hrelated) & Hpmm).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hrelated) as Hhart.
  pose proof (ScalarAccessBoardExactPmaSfence.scalar_exact_board_sfence_permission_reflect
    h s Hhart Hperm) as Hallowed.
  assert (Hcanonical : forall addr, sfence_va_selector h rs1 = Some addr ->
    sv39_va_canonical addr = true).
  { intros addr Hselector. unfold sfence_va_selector in Hselector.
    destruct (bool_decide (bv_unsigned rs1 = 0)) eqn:Hzero; [discriminate|].
    inversion Hselector; subst addr.
    rewrite (R_hart_xregs h s Hhart rs1).
    apply bool_decide_eq_false_1 in Hzero. exact (Hva_canonical Hzero). }
  destruct Hdecoders as (Hsource_decode & decoder & td & Hmisa & Hdecode & Hreads).
  assert (Hdecode_on_misa : forall sd,
    ST.register_lookup sail_r_misa sd = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      sd (scalar_sfence_selected_sail rs1 rs2) sd trace).
  { intros sd Hsame. exists td.
    eapply replay_register_reads; [exact Hdecode|].
    eapply Forall_impl; [|exact Hreads].
    intros [T event answer] Hevent.
    destruct event; cbn [scalar_sfence_decoder_read read_event_agrees] in *; try contradiction.
    now rewrite Hevent, Hmisa, Hsame. }
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches initial_ram disk sectors
    sys h s step_no waiting final final_mem trace info raw (conj Hreach (conj Hcoherent Hrelated))
    Hactual Hretired Htyped Hcompressed eq_refl)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & Htrace).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final final_mem trace
    Hrelated Hwait Hactual Hretired) as Hnone.
  destruct Hmatching as (Hsource_fetch & Hbus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
    Hcoherent Hsource_fetch Hbus) as [Hicache _].
  rewrite Hsource_decode in Hsource_fetch.
  destruct (scalar_exact_board_sfence_selected_from_fetch_with_controls 0x80000000 sys h s step_no
    raw rs1 rs2 tlb ic fetch_txns Hrelated Hwait Hnone Hallowed Hcanonical Hdecode_on_misa
    (conj Hsource_fetch (conj Hbus (ex_intro _ fetched (ex_intro _ t_fetch
      (conj Hfetch (conj Hfetched_cache Hframe)))))) Htrace)
    as (expected & expected_trace & Hsource & Hrun & _ & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (Hwaiting & Hend & Hmem & _).
  subst expected.
  split; [exact Hwaiting|].
  exists fetch_txns, tlb, ic.
  split; [exact Hsource|]. split; [reflexivity|].
  split; [exact (scalar_exact_boundary_cache _ _ _ _ Hnext)|].
  split; [reflexivity|]. split; [exact Hclock|]. split; [|exact (conj Hmem Hcontrols)].
  split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)].
  split.
  - destruct Hclock as [[Hschedule _ _] _].
    eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  - exact (conj Hicache Hnext).
Qed.

Definition scalar_exact_board_observed_sfence_selected_input i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  scalar_exact_board_sfence_permitted s /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info rs1 rs2,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      scalar_exact_board_sfence_decoded s (ST.instr_info_instbits info) rs1 rs2 /\
      (bv_unsigned rs1 <> 0 -> sv39_va_canonical (sail_xread s rs1) = true).

Theorem scalar_exact_board_observed_sfence_selected_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_sfence_selected_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hperm & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & rs1 & rs2 & Htyped &
    Hcompressed & Hdecode & Hcanonical).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  assert (Hretired : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome.
    change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
    rewrite Hactive.
    exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))).
    exact (conj Htyped eq_refl). }
  destruct (scalar_exact_board_reachable_observed_sfence_selected_round initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info rs1 rs2
    (conj Hinvariant Hpmm) Hrun Hretired ltac:(now rewrite Hactive)
    Hcompressed Hperm Hdecode Hcanonical)
    as (_ & txns & tlb & ic & Hsource & _ & _ & _ & Hclock & Hnext & Hmem & Hcontrols).
  eexists _, _, (mkHartMacroObservation HRetired txns).
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired). now rewrite Hexit.
  - exact Hclock.
  - exact (proj1 Hnext).
  - exact Hcontrols.
Qed.

Theorem scalar_exact_board_observed_sfence_selected_input_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_actual_macro_matcher initial_ram disk sectors scalar_exact_board_observed_sfence_selected_input.
Proof.
  exact (scalar_exact_board_actual_macro_matcher_of_ram_outcomes initial_ram disk sectors
    scalar_exact_board_observed_sfence_selected_input
    (scalar_exact_board_observed_sfence_selected_ram_outcome_matcher initial_ram disk sectors)).
Qed.

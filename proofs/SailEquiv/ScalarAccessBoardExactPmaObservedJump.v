(** * Replay a typed JAL or JALR retirement with its link and redirect *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  HartStateEquiv PCBridge XRegBridge DecodeEquiv_Jump JumpComposition ICacheBoundary
  ScalarAccessJumpRawDecode ScalarAccessSourceBoardMacro ScalarAccessBoardControls
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaRetiredBaseFetch ScalarAccessBoardExactPmaJump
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

Definition scalar_observed_base_jump_word (raw : word32) : Prop :=
  bv_extract 0 7 raw = Z_to_bv 7 0x6f \/
  (bv_extract 0 7 raw = Z_to_bv 7 0x67 /\ bv_extract 12 3 raw = Z_to_bv 3 0).

Lemma scalar_observed_base_jump_word_encoding h raw :
  scalar_observed_base_jump_word raw ->
  exists source_insn sail_insn rd next_pc,
    scalar_exact_board_jump_encoding h raw source_insn sail_insn rd next_pc.
Proof.
  intros [Hop | [Hop Hfunct]].
  - rewrite <- (scalar_jal_raw_encode raw Hop).
    do 4 eexists. exact (ScalarExactBoardJal h (scalar_raw_jal_immediate raw) (bv_extract 7 5 raw)).
  - rewrite <- (scalar_jalr_raw_encode raw Hop Hfunct).
    do 4 eexists. exact (ScalarExactBoardJalr h (bv_extract 20 12 raw) (bv_extract 15 5 raw)
      (bv_extract 7 5 raw)).
Qed.

Theorem scalar_exact_board_reachable_observed_jump_round `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let raw := ST.instr_info_instbits info in
  let link := bv_add_Z (hart_pc h) 4 in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  scalar_observed_base_jump_word raw ->
  waiting = false /\
  exists fetch_txns tlb ic source_insn sail_insn rd next_pc,
    let h_read := set_icache (set_tlb h tlb) ic in
    let h' := set_sbuf (retire_to (write_xreg h_read rd link) next_pc) [] in
    let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
    scalar_exact_board_jump_encoding h raw source_insn sail_insn rd next_pc /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired fetch_txns) h' (sys_ram sys) /\
    sail_pc final = next_pc /\
    sail_xread final rd = (if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0 else link) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' final /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys' /\ scalar_board_controls_preserved s final.
Proof.
  intros initial raw link Hboundary Hactual Hretired Htyped Hcompressed Hword.
  pose proof Hboundary as ((Hreach & Hcoherent & Hrelated) & Hpmm).
  destruct (scalar_observed_base_jump_word_encoding h raw Hword)
    as (source_insn & sail_insn & rd & next_pc & Hencoding).
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches initial_ram disk sectors
    sys h s step_no waiting final final_mem trace info raw (conj Hreach (conj Hcoherent Hrelated))
    Hactual Hretired Htyped Hcompressed eq_refl)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & Htrace).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final final_mem trace
    Hrelated Hwait Hactual Hretired) as Hnone.
  destruct Hmatching as (Hsource & Hbus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
    Hcoherent Hsource Hbus) as [Hicache _].
  destruct (scalar_exact_board_jump_from_matched_fetch_with_controls 0x80000000 sys h s step_no
    raw source_insn sail_insn rd next_pc tlb ic fetch_txns Hrelated Hwait Hnone Hencoding Hsource Hbus
    (ex_intro _ fetched (ex_intro _ t_fetch (conj Hfetch (conj Hfetched_cache Hframe)))) Htrace)
    as (expected & expected_trace & Hsource_macro & Hrun & _ & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (Hwaiting & Hend & Hmem & _).
  subst expected.
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (h' := set_sbuf (retire_to (write_xreg h_read rd link) next_pc) []).
  assert (Hpc : hart_pc h' = next_pc) by reflexivity.
  assert (Hlink : read_xreg h' rd =
      (if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0 else link)).
  { unfold read_xreg, h', retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); [reflexivity|].
    change ((if bool_decide (rd = rd) then link else hart_xregs h_read rd) = link).
    now rewrite bool_decide_eq_true_2 by reflexivity. }
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hnext) as Hfinal_hart.
  assert (Hfinal_cache : icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
  { unfold h', retire_to, write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache. }
  split; [exact Hwaiting|].
  exists fetch_txns, tlb, ic, source_insn, sail_insn, rd, next_pc.
  split; [exact Hencoding|]. split; [exact Hsource_macro|].
  split.
  { rewrite <- Hpc. symmetry. exact (R_hart_pc _ _ Hfinal_hart). }
  split.
  { rewrite <- Hlink. symmetry. exact (R_hart_xregs _ _ Hfinal_hart rd). }
  split; [exact Hclock|]. split; [|exact (conj Hmem Hcontrols)].
  split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)].
  split.
  - destruct Hclock as [[Hschedule _ _] _].
    eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  - exact (conj Hfinal_cache Hnext).
Qed.

Definition scalar_exact_board_observed_jump_input i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      scalar_observed_base_jump_word (ST.instr_info_instbits info).

Theorem scalar_exact_board_observed_jump_ram_outcome_matcher `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_jump_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & Htyped & Hcompressed & Hword).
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
  destruct (scalar_exact_board_reachable_observed_jump_round initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info (conj Hinvariant Hpmm) Hrun Hretired
    ltac:(now rewrite Hactive) Hcompressed Hword)
    as (_ & txns & tlb & ic & source_insn & sail_insn & rd & pc &
      _ & Hsource & _ & _ & Hclock & Hnext & Hmem & Hcontrols).
  eexists _, _, (mkHartMacroObservation HRetired txns).
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired). now rewrite Hexit.
  - exact Hclock.
  - exact (proj1 Hnext).
  - exact Hcontrols.
Qed.

Theorem scalar_exact_board_observed_jump_input_matcher `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_actual_macro_matcher initial_ram disk sectors
    scalar_exact_board_observed_jump_input.
Proof.
  exact (scalar_exact_board_actual_macro_matcher_of_ram_outcomes initial_ram disk sectors
    scalar_exact_board_observed_jump_input
    (scalar_exact_board_observed_jump_ram_outcome_matcher initial_ram disk sectors)).
Qed.

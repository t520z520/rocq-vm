(** * Give automatic WFI idle and wake their exact RAM outcome labels *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  ClockBridge IrqEquivUpdateFull HartStateEquiv WfiBoundary WfiEquivWake TryStepSuccess ICacheBoundary
  ScalarAccessUpdateMip ScalarAccessSourceBoardMacro ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaWfiIdle ScalarAccessBoardExactPmaWfiWake.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Lemma scalar_wfi_idle_controls s :
  scalar_board_controls_preserved s
    (tick_clock_state (sample_retirement_state (sail_mip_before_callback s))).
Proof.
  intros r Hr. unfold scalar_board_control_registers in Hr.
  repeat destruct Hr as [<-|Hr]; try contradiction;
    rewrite tick_clock_lookup_other, sample_retirement_lookup_other,
      ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; reflexivity.
Qed.

Local Lemma scalar_wfi_wake_controls s :
  scalar_board_controls_preserved s
    (tick_clock_state (successful_try_step_state
      (sail_wake_active_state (sample_retirement_state (sail_mip_before_callback s))))).
Proof.
  intros r Hr. rewrite (scalar_board_controls_through_clock _ r Hr).
  unfold sail_wake_active_state, scalar_board_control_registers in *.
  repeat destruct Hr as [<-|Hr]; try contradiction;
    rewrite register_lookup_set_other, sample_retirement_lookup_other,
      ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; reflexivity.
Qed.

Lemma scalar_exact_board_clocked_postlude_from_exact `{FloatOps} step_no sys h s h' final waiting trace ram :
  let sys' := scalar_source_board_tick (scalar_source_board h' sys ram) in
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' ->
  sail_macro_step handle step_no false (fun _ => true)
    s (board_memory sys) waiting final (board_memory sys') trace ->
  R_scalar_exact_board_boundary 0x80000000 sys' h' final ->
  scalar_board_controls_preserved s final ->
  scalar_board_clocked_macro_execution board step_no sys h s sys' h' final.
Proof.
  intros sys' Hsteps Hrun Hexact Hcontrols.
  apply scalar_board_clocked_macro_from_controls; [|exact Hcontrols].
  eapply (scalar_board_macro_execution_from_clocked_ram_postlude
    board step_no sys h s h' final ram waiting trace Hsteps).
  - exact Hrun.
  - exact (scalar_exact_boundary_sbuf_empty _ _ _ _ Hexact).
  - exact (scalar_exact_boundary_hart _ _ _ _ Hexact).
  - exact (scalar_exact_boundary_devices _ _ _ _ Hexact).
  - exact (scalar_exact_boundary_cache _ _ _ _ Hexact).
  - exact Hcontrols.
  - exact (scalar_exact_boundary_software_mip _ _ _ _ Hexact).
Qed.

Section LabelledWaiting.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_labelled_waiting_input i s (_ : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  exists info, ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_WAITING (ST.WAIT_WFI, info).

Local Lemma scalar_exact_board_waiting_outcome_of_canonical
    i sys h s waiting final final_mem trace h' expected expected_wait expected_trace outcome :
  let ram := sys_ram sys in
  let sys' := scalar_source_board_tick (scalar_source_board h' sys ram) in
  let observation := mkHartMacroObservation outcome [] in
  input_exit_wait i = false ->
  boundary sys h s ->
  icache_byte_matches_ram ram (hart_icache h') ->
  sail_macro_step handle (input_step_no i) false (fun _ => true)
    s (board_memory sys) waiting final final_mem trace ->
  hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) bus h ram observation h' ram ->
  sail_macro_step handle (input_step_no i) false (fun _ => true)
    s (board_memory sys) expected_wait expected (board_memory sys) expected_trace ->
  sail_macro_observes_hart_outcome handle (input_step_no i) false
    s (board_memory sys) expected_wait expected_trace outcome ->
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' ->
  R_scalar_exact_board_boundary 0x80000000 sys' h' expected ->
  scalar_board_controls_preserved s expected ->
  exists sys1 h1 obs,
    final_mem = board_memory sys1 /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors
      i sys h s waiting sys1 h1 final trace obs.
Proof.
  intros ram sys' observation Hexit (Hreach & _ & _) Hcache Hactual Hsource
    Hcanonical Hobserved Hsteps Hexact Hcontrols.
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hcanonical)
    as (Hwait & Hend & Hmemory & Htrace).
  subst expected_wait expected expected_trace.
  exists sys', h', observation. split; [exact Hmemory|].
  constructor; [exact Hsource| | | |exact Hcontrols].
  - now rewrite Hexit.
  - exact (scalar_exact_board_clocked_postlude_from_exact (input_step_no i) sys h s
      h' final waiting trace ram Hsteps Hcanonical Hexact Hcontrols).
  - split.
    + eapply rt_trans; [exact Hreach|].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hsteps).
    + exact (conj Hcache Hexact).
Qed.

Theorem scalar_exact_board_labelled_waiting_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_labelled_waiting_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ (Hexit & Htick & info & Hwaiting) Hrun.
  pose proof Hinvariant as (_ & Hcoherent & Hboundary).
  assert (Hwait : hart_wait h = true).
  { apply (proj2 (proj1 (R_hart_wait _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)))).
    now exists ST.WAIT_WFI, info. }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hactual.
  destruct (decide (pending_interrupts (hart_csr h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = Z_to_bv 64 0)) as [Hquiet | Hpending].
  - destruct (scalar_exact_board_wfi_idle_macro 0x80000000 sys h s (input_step_no i)
      Hboundary Hwait Hquiet) as (expected_trace & Hsource & Hrun' & Hobs & Hsteps & Hnext).
    exact (scalar_exact_board_waiting_outcome_of_canonical i sys h s waiting final final_mem trace
      (tick_waiting_hart h) _ _ expected_trace HWfiIdle Hexit Hinvariant Hcoherent Hactual Hsource Hrun' Hobs Hsteps Hnext
      (scalar_wfi_idle_controls s)).
  - destruct (scalar_exact_board_wfi_wake_macro 0x80000000 sys h s (input_step_no i)
      Hboundary Hwait Hpending) as (expected_trace & Hsource & Hrun' & Hobs & Hsteps & Hnext).
    exact (scalar_exact_board_waiting_outcome_of_canonical i sys h s waiting final final_mem trace
      (retire_waiting_wfi h) _ _ expected_trace HWfiWake Hexit Hinvariant Hcoherent Hactual Hsource Hrun' Hobs Hsteps Hnext
      (scalar_wfi_wake_controls s)).
Qed.

End LabelledWaiting.

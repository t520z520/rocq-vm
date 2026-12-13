(** * Generated sampled wake admission for the exact board WFI round *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule ClockBridge ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaWfiWakeReplay
  ScalarAccessBoardExactPmaWfiWake
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessSourceBoardMacro ScalarAccessUpdateMip IrqEquivUpdateFull
  ScalarAccessExactBoardSpecialControlGeneratedReachable
  WfiEquivWake TryStepSuccess ScalarAccessBoardPostlude
  ScalarAccessReadRunInversion ICacheBoundary HartStateEquiv
  ScalarAccessPointerMask SailRunDeterminism SailRun SeqMacroOutcome
  BoundaryOutcomeAgreement ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPmaRamOutcomeSchedule.

Open Scope Z_scope.

Section GeneratedWake.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition wake_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

(** Generated-only wake admission: exactly the sampled-probe evidence used by
    the existing exact wake replay. *)
Definition scalar_exact_board_generated_wfi_wake_admissible
    (i : macro_input) (s : ST.regstate) (mem : SailPhysicalMemory) : Prop :=
  scalar_exact_board_wfi_wake_admissible i s mem.

Inductive scalar_exact_board_generated_special_plus_wake
    (i : macro_input) (s : ST.regstate) (mem : SailPhysicalMemory) : Prop :=
| GeneratedSpecialCase :
    scalar_exact_board_generated_special_generated_only i s mem ->
    scalar_exact_board_generated_special_plus_wake i s mem
| GeneratedWfiWakeCase :
    scalar_exact_board_generated_wfi_wake_admissible i s mem ->
    scalar_exact_board_generated_special_plus_wake i s mem.

(** A generated sampled wake forces the board-side pending predicate.  This
    lemma is the bridge used to specialize the general WFI waiting round to
    its wake outcome. *)
Lemma scalar_exact_board_generated_wfi_wake_pending
    i sys h s mem :
  mem = wake_memory sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  scalar_exact_board_generated_wfi_wake_admissible i s mem ->
  pending_interrupts (hart_csr h)
    (derive_irqs (sail_rva20s64_board_config 0x80000000) sys 0)
    (clint_mtime (sys_clint sys)) <> Z_to_bv 64 0.
Proof.
  intros Hmem Hboundary Hadmit.
  destruct Hadmit as (_ & _ & _ & sampled & Hprobe).
  pose proof (scalar_exact_board_sampled_wake_agrees 0x80000000 sys h s
    true sampled Hboundary Hprobe) as Hdecision.
  apply bool_decide_eq_true_1 in Hdecision.
  exact Hdecision.
Qed.

(** Package the concrete generated wake macro as a full RAM outcome round.
    The admission supplies clock policy and sampled wake; control registers
    are framed directly through the wake-active and successful-postlude states. *)
Theorem scalar_exact_board_generated_wfi_wake_typed_round
    i sys h s :
  let board := sail_rva20s64_board_config 0x80000000 in
  let mem := wake_memory sys in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let h1 := retire_waiting_wfi h in
  let s1 := tick_clock_state (successful_try_step_state (sail_wake_active_state sampled)) in
  let sys1 := scalar_source_board_tick (scalar_source_board h1 sys (sys_ram sys)) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_pmm_disabled s PrivM ->
  scalar_exact_board_generated_wfi_wake_admissible i s mem ->
  exists trace,
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s false
      sys1 h1 s1 trace (mkHartMacroObservation HWfiWake []) /\
    sail_macro_step (sail_scalar_physical_effects board) (input_step_no i)
      (input_exit_wait i) (input_tick i) s mem false s1 (wake_memory sys1) trace.
Proof.
  intros board mem sampled h1 s1 sys1 Hinv Hpmm Hadmit.
  destruct Hinv as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_board_generated_wfi_wake_pending
    i sys h s mem eq_refl Hboundary Hadmit) as Hpending.
  destruct Hadmit as (Hexit & [Hticks _] & [info Hwaiting] & probe & Hprobe).
  assert (Hwait : hart_wait h = true).
  { pose proof (R_hart_wait _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hrel.
    apply (proj2 (proj1 Hrel)). exists ST.WAIT_WFI, info. exact Hwaiting. }
  destruct (scalar_exact_board_wfi_wake_macro 0x80000000 sys h s
    (input_step_no i) Hboundary Hwait Hpending)
    as (trace & Hsource & Hrun & Houtcome & Hschedule & Hnext).
  assert (Hcontrol : scalar_board_controls_preserved s s1).
  { intros r Hin. unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      unfold s1, sampled, sail_wake_active_state;
      try rewrite tick_clock_lookup_other by reflexivity;
      try rewrite successful_try_step_state_lookup_other by reflexivity;
      try rewrite register_lookup_set_other by reflexivity;
      try rewrite sample_retirement_lookup_other by reflexivity;
      try rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity;
      reflexivity. }
  assert (Hmacro : scalar_board_macro_execution board (input_step_no i) sys h s sys1 h1 s1).
  { eapply scalar_board_macro_execution_from_clocked_ram_postlude
      with (ram' := sys_ram sys) (waiting := false) (trace := trace).
    - exact Hschedule.
    - change (sail_macro_step (sail_scalar_physical_effects board) (input_step_no i)
        false (fun _ => true) s mem false s1 (wake_memory sys1) trace).
      exact Hrun.
    - exact (scalar_exact_boundary_sbuf_empty _ _ _ _ Hnext).
    - exact (scalar_exact_boundary_hart _ _ _ _ Hnext).
    - exact (scalar_exact_boundary_devices _ _ _ _ Hnext).
    - exact (scalar_exact_boundary_cache _ _ _ _ Hnext).
    - exact Hcontrol.
    - exact (scalar_exact_boundary_software_mip _ _ _ _ Hnext). }
  assert (Hclocked : scalar_board_clocked_macro_execution board
      (input_step_no i) sys h s sys1 h1 s1).
  { now apply scalar_board_clocked_macro_from_controls. }
  assert (Hcoherent1 : icache_byte_matches_ram (sys_ram sys1) (hart_icache h1)).
  { change (icache_byte_matches_ram (sys_ram sys) (hart_icache h)). exact Hcoherent. }
  assert (Hreach1 : clos_refl_trans SysState
      (fun before after => exists event, sys_step board before event after)
      (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys1).
  { eapply rt_trans; [exact Hreach|].
    apply scalar_exact_board_silent_steps_reachable. exact Hschedule. }
  assert (Hinv1 : scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys1 h1 s1).
  { unfold scalar_exact_board_fetch_fault_invariant. split; [exact Hreach1|].
    split; [exact Hcoherent1|exact Hnext]. }
  exists trace. split.
  - constructor.
    + exact Hsource.
    + change (sail_macro_observes_hart_outcome
        (sail_scalar_physical_effects board) (input_step_no i) (input_exit_wait i)
        s mem false trace HWfiWake).
      rewrite Hexit. exact Houtcome.
    + exact Hclocked.
    + exact Hinv1.
    + exact Hcontrol.
  - rewrite Hexit.
    unfold sail_macro_step, sail_macro_program in Hrun |- *.
    destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
      as (after_step & result & tstep & tclock & Hstep & Hclock & ->).
    eapply sail_run_bind; [exact Hstep|]. rewrite (Hticks result). exact Hclock.
Qed.

(** Determinism lifts the canonical typed wake round to any actual Sail macro
    execution admitted by the generated wake classifier. *)
Theorem scalar_exact_board_generated_wfi_wake_ram_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_generated_wfi_wake_admissible.
Proof.
  intros i sys h s waiting s1 mem1 trace Hinv Hpmm Hadmit Hrun.
  destruct (scalar_exact_board_generated_wfi_wake_typed_round
    i sys h s Hinv Hpmm Hadmit)
    as (expected_trace & Hround & Hexpected).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hrun Hexpected) as (Hwaiting & Hstate & Hmem & Htrace).
  subst waiting s1 mem1 trace.
  exists (scalar_source_board_tick
      (scalar_source_board (retire_waiting_wfi h) sys (sys_ram sys))).
  exists (retire_waiting_wfi h).
  exists (mkHartMacroObservation HWfiWake []).
  split; [reflexivity|].
  exact Hround.
Qed.

(** Preserve the existing generated special-control cases and add generated
    WFI wake as another admissible source for the same RAM outcome schedule. *)
Theorem scalar_exact_board_generated_special_plus_wake_ram_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_generated_special_plus_wake.
Proof.
  intros i sys h s waiting s1 mem1 trace Hinv Hpmm Hadmit Hrun.
  destruct Hadmit as [Hspecial | Hwake].
  - eapply scalar_exact_board_generated_special_generated_only_schedule_matcher;
      eauto.
  - eapply scalar_exact_board_generated_wfi_wake_ram_outcome_matcher;
      eauto.
Qed.

End GeneratedWake.


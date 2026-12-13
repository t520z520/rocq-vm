(** Package the checked idle WFI round as one typed RAM round. *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs ClockBridge IrqEquivUpdateFull ScalarAccessReadRunInversion SeqMacroOutcome
  ICacheBoundary BoundaryOutcomeAgreement
  MacroSchedule ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaWfiIdle
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessSourceBoardMacro ScalarAccessUpdateMip ScalarAccessBoardInitialBare.
Import ListNotations.

Open Scope Z_scope.

Theorem scalar_exact_board_wfi_idle_typed_round `{FloatOps}
    ram disk sectors i sys h s :
  let board := sail_rva20s64_board_config 0x80000000 in
  let s1 := tick_clock_state (sample_retirement_state (sail_mip_before_callback s)) in
  let h1 := tick_waiting_hart h in
  let sys1 := scalar_source_board_tick (scalar_source_board h1 sys (sys_ram sys)) in
  scalar_exact_board_fetch_fault_invariant ram disk sectors sys h s ->
  hart_wait h = true ->
  pending_interrupts (hart_csr h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = Z_to_bv 64 0 ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  exists trace, scalar_exact_board_ram_outcome_round ram disk sectors i sys h s true sys1 h1 s1
    trace (mkHartMacroObservation HWfiIdle []) /\
    sail_macro_step (sail_scalar_physical_effects board) (input_step_no i)
      (input_exit_wait i) (input_tick i) s
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) true s1
      (mkSailPhysicalMemory (sys_rom sys1) (sys_ram sys1)) trace.
Proof.
  intros board s1 h1 sys1 Hboundary Hwait Hquiet Hexit Hticks.
  destruct Hboundary as [Hreach0 [Hcoherent0 Hexact]].
  destruct (scalar_exact_board_wfi_idle_macro 0x80000000 sys h s (input_step_no i)
      Hexact Hwait Hquiet)
    as (trace & Hsource & Hrun & Houtcome & Hschedule & Hfinal).
  assert (Hcontrol : scalar_board_controls_preserved s s1).
  { unfold scalar_board_controls_preserved. intros r Hin.
    unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      unfold s1;
      rewrite tick_clock_lookup_other, sample_retirement_lookup_other,
        ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity;
      reflexivity. }
  assert (Hcoherent : icache_byte_matches_ram (sys_ram sys1) (hart_icache h1)).
  { change (icache_byte_matches_ram (sys_ram sys) (hart_icache h)).
    exact Hcoherent0. }
  assert (Hreach : clos_refl_trans SysState
      (fun before after => exists event, sys_step board before event after)
      (scalar_board_reset_sys 0x80000000 ram disk sectors) sys1).
  { eapply rt_trans; [exact Hreach0|].
    apply scalar_exact_board_silent_steps_reachable. exact Hschedule. }
  assert (Hinv : scalar_exact_board_fetch_fault_invariant ram disk sectors sys1 h1 s1).
  { unfold scalar_exact_board_fetch_fault_invariant. split; [|split]; assumption. }
  destruct Hfinal as [Hsingle1 Hhart01 Hbuf1 Hrel1 Hdev1 Hcache1 Hctl1
    Hsoft1 Hwait1 Hreserve1 Hclock1 Hmisa1 Hmhartid1].
  assert (Hmacro : scalar_board_macro_execution board (input_step_no i) sys h s sys1 h1 s1).
  { eapply scalar_board_macro_execution_from_clocked_ram_postlude with
      (ram' := sys_ram sys) (waiting := true) (trace := trace).
    - exact Hschedule.
    - change (sail_macro_step (sail_scalar_physical_effects board) (input_step_no i) false
        (fun _ => true) s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) true s1
        (mkSailPhysicalMemory (sys_rom sys1) (sys_ram sys1)) trace).
      exact Hrun.
    - exact Hbuf1.
    - exact Hrel1.
    - exact Hdev1.
    - exact Hcache1.
    - exact Hcontrol.
    - exact Hsoft1. }
  exists trace. split.
  - constructor.
    + exact Hsource.
    + change (sail_macro_observes_hart_outcome
        (sail_scalar_physical_effects board) (input_step_no i) (input_exit_wait i)
        s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) true trace HWfiIdle).
      rewrite Hexit. exact Houtcome.
    + eapply scalar_board_clocked_macro_from_controls; eauto.
    + exact Hinv.
    + exact Hcontrol.
  - rewrite Hexit.
    unfold sail_macro_step, sail_macro_program in Hrun |- *.
    destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
      as (after_step & result & tstep & tclock & Hstep & Hclock & ->).
    eapply sail_run_bind; [exact Hstep|].
    rewrite (Hticks result). exact Hclock.
Qed.

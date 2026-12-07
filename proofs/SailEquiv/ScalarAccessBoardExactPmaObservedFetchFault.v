(** * Derive a fetch fault round from the actual generated fault observation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  HartStateEquiv ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaObservedTrapFetchMatch
  ScalarAccessActiveFetchInstructionBits ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_fetch_fault_input
    i s (mem : SailPhysicalMemory) : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists context,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting (ST.Step_Fetch_Failure context)).

Theorem scalar_exact_board_match_observed_fetch_fault_round_with_controls `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_fetch_fault_input i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h',
    scalar_exact_board_fetch_fault_round i sys h s waiting final trace sys' h' /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys' /\
    scalar_board_controls_preserved s final.
Proof.
  intros Hinvariant (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (context & Htyped).
  pose proof Hrun as Hfixed. rewrite Hexit, Htick in Hfixed. rewrite Hexit in Htyped.
  set (trap := ST.ExceptionContext_trap context).
  set (cause := uint (Sail.exceptionType_bits_forwards trap)).
  set (address := Sail.tval (Sail.xtval_exception_value trap (ST.ExceptionContext_excinfo context))).
  assert (Hobserve : sail_macro_observes_hart_outcome handle (input_step_no i) false
    s (board_memory sys) waiting trace (HTrap false cause address)).
  { eexists. split; [exact Htyped|reflexivity]. }
  destruct (scalar_exact_board_reachable_observed_sync_trap_fetch_matches initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace cause address Hinvariant Hfixed Hobserve)
    as (Hwait & observed & executed & t_irq & t_dispatch & t_active & txns & source & result & tlb &
      fetched & t_fetch & _ & _ & Hdispatch & Hbody & Hobserved & _ & _ & Hmatch).
  pose proof (sail_macro_observation_unique handle (input_step_no i) false (fun _ => true)
    _ s (board_memory sys) waiting final final_mem trace waiting final final_mem trace Hfixed Hfixed
    _ _ Hobserved Htyped) as Hselected.
  assert (Hstep : observed = ST.Step_Fetch_Failure context).
  { exact (f_equal smo_raw_step Hselected). }
  rewrite Hstep in Hbody.
  pose proof Hmatch as (_ & _ & _ & Hfetch & _).
  pose proof (sail_scalar_run_hart_active_fetch_origin board (input_step_no i)
    _ (board_memory sys) fetched (board_memory sys) result t_dispatch t_fetch executed t_active
    (ST.Step_Fetch_Failure context) Hdispatch Hfetch Hbody) as Hfault.
  change (result = ST.F_Error context) in Hfault. subst result.
  apply (scalar_exact_board_match_fetch_fault_round_with_controls initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant); [|exact Hrun].
  split; [exact Hexit|]. split.
  - intros wait. now rewrite Htick.
  - pose proof Hinvariant as (_ & _ & Hboundary).
    split; [exact (R_hart_active h s (scalar_exact_boundary_hart _ _ _ _ Hboundary) Hwait)|].
    split; [now exists t_dispatch|]. now exists context, (fetched, board_memory sys), t_fetch.
Qed.

Corollary scalar_exact_board_match_observed_fetch_fault_round `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_fetch_fault_input i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h',
    scalar_exact_board_fetch_fault_round i sys h s waiting final trace sys' h' /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys'.
Proof.
  intros Hinvariant Hadmit Hrun.
  destruct (scalar_exact_board_match_observed_fetch_fault_round_with_controls
    initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hadmit Hrun)
    as (sys' & h' & Hround & Hnext & Hmemory & _).
  exists sys', h'. exact (conj Hround (conj Hnext Hmemory)).
Qed.

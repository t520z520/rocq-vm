(** * Generated dispatch prefixes for the exact ECALL and EBREAK matcher *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailMacroOutcome SailStepObservation BoundaryOutcomeAgreement MacroSchedule
  SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaObservedSoftwareTrap
  ScalarAccessBoardExactPmaObservedCompressedBreakpoint EcallEbreakEquiv_RvcActiveMacro
  ScalarAccessBoardExactPmaObservedSoftwareTrapDerivedLabel.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_exact_board_generated_software_trap_input
    i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists fault_priv context fault_pc info middle before after,
      waiting = false /\
      sail_run handle (sail_try_step_dispatch (input_step_no i) false)
        (s, mem) (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))
        middle before /\
      trace = before ++ after /\
      ST.instr_info_compressed info = false /\
      scalar_observed_base_software_trap_word (ST.instr_info_instbits info).

Theorem scalar_exact_board_generated_software_trap_ram_outcome_matcher
    `{FloatOps} (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z) :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_generated_software_trap_input.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hpmm Hadmit Hrun.
  eapply scalar_exact_board_observed_software_trap_weak_input_outcome_matcher;
    [exact Hboundary | exact Hpmm | | exact Hrun].
  destruct Hadmit as (Hexit & Htick & Hdispatch).
  split; [exact Hexit|]. split; [exact Htick|].
  intros sys' h' waiting' final' mem' trace' _ _ Hrun'.
  destruct (Hdispatch waiting' final' mem' trace' Hrun') as
    (fault_priv & context & fault_pc & info & middle & before & after &
      Hwaiting & Hprefix & Htrace & Hcompressed & Hword).
  pose (trap := ST.ExceptionContext_trap context).
  exists fault_priv, context, fault_pc, info,
    (uint (Sail.exceptionType_bits_forwards trap)),
    (Sail.tval (Sail.xtval_exception_value trap (ST.ExceptionContext_excinfo context))).
  cbv zeta.
  split; [exact Hwaiting|].
  split; [|exact (conj Hcompressed (conj Hword eq_refl))].
  split; [reflexivity|].
  exists (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info)),
    middle, before, after.
  rewrite Hexit.
  repeat split; first [assumption | reflexivity].
Qed.

Definition scalar_exact_board_generated_compressed_breakpoint_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists fault_priv context fault_pc info middle before after,
      sail_run handle (sail_try_step_dispatch (input_step_no i) false)
        (s, mem) (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))
        middle before /\
      trace = before ++ after /\
      ST.instr_info_compressed info = true /\
      ST.instr_info_instbits info = zext32 c_ebreak_half.

Theorem scalar_exact_board_generated_compressed_breakpoint_ram_outcome_matcher
    `{FloatOps} (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z) :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_generated_compressed_breakpoint_input.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hpmm Hadmit Hrun.
  eapply scalar_exact_board_observed_compressed_breakpoint_ram_outcome_matcher;
    [exact Hboundary | exact Hpmm | | exact Hrun].
  destruct Hadmit as (Hexit & Htick & Hdispatch).
  split; [exact Hexit|]. split; [exact Htick|].
  intros waiting' final' mem' trace' Hrun'.
  destruct (Hdispatch waiting' final' mem' trace' Hrun') as
    (fault_priv & context & fault_pc & info & middle & before & after &
      Hprefix & Htrace & Hcompressed & Hword).
  exists fault_priv, context, fault_pc, info.
  split; [|exact (conj Hcompressed Hword)].
  split; [reflexivity|].
  exists (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info)),
    middle, before, after.
  rewrite Hexit.
  repeat split; first [assumption | reflexivity].
Qed.

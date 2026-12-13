(** * Use the computed opcode classifier on actual base ALU retirement bits *)
From Stdlib Require Import ZArith.
From stdpp Require Import base gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  ScalarAccessBaseAluClassifier ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaBaseAluSchedule.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_exact_board_raw_base_alu_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      is_Some (scalar_base_alu_classify (ST.instr_info_instbits info)).

Theorem scalar_exact_board_raw_base_alu_input_iff i s mem :
  scalar_exact_board_raw_base_alu_input i s mem <->
  scalar_exact_board_observed_base_alu_input i s mem.
Proof.
  split.
  - intros (Hexit & Htick & Hadmit).
    split; [exact Hexit|]. split; [exact Htick|].
    intros waiting final final_mem trace Hrun.
    destruct (Hadmit waiting final final_mem trace Hrun)
      as (info & Htyped & Hcompressed & ([c rd] & Hclassify)).
    exists info, c, rd. refine (conj Htyped (conj Hcompressed _)).
    exact (scalar_base_alu_classify_sound _ _ _ Hclassify).
  - intros (Hexit & Htick & Hadmit).
    split; [exact Hexit|]. split; [exact Htick|].
    intros waiting final final_mem trace Hrun.
    destruct (Hadmit waiting final final_mem trace Hrun)
      as (info & c & rd & Htyped & Hcompressed & Hbits).
    exists info. refine (conj Htyped (conj Hcompressed _)).
    destruct (scalar_base_alu_classify_complete _ (ex_intro _ c (ex_intro _ rd Hbits)))
      as (found & destination & Hclassify).
    now exists (found, destination).
Qed.

Theorem scalar_exact_board_raw_base_alu_outcome_matcher `{FloatOps}
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z) :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_raw_base_alu_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  exact (scalar_exact_board_observed_base_alu_outcome_matcher initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hpmm
    (proj1 (scalar_exact_board_raw_base_alu_input_iff i s _) Hadmit) Hrun).
Qed.

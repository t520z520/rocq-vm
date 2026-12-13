(** * Give observed C.ADDI fields an exact RAM outcome schedule *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Decode Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  RvcDecode ScalarAccessBoardDispatchRvcAluCoverage
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRvcAluSchedule.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Section ObservedCAddi.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_observed_c_addi_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists (info : ST.instr_info) (half : word16),
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = true /\
      ST.instr_info_instbits info = bv_zero_extend 32 half /\
      bv_extract 0 2 half = Z_to_bv 2 1 /\
      bv_extract 13 3 half = Z_to_bv 3 0 /\
      bv_extract 7 5 half <> rvc_x0.


Theorem scalar_exact_board_observed_c_addi_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_c_addi_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  eapply (scalar_exact_board_observed_rvc_alu_outcome_matcher initial_ram disk sectors);
    [exact Hinvariant|exact Hpmm| |exact Hrun].
  destruct Hadmit as (Hexit & Htick & Hfields).
  split; [exact Hexit|]. split; [exact Htick|].
  intros w sf mf tr Hactual.
  destruct (Hfields w sf mf tr Hactual)
    as (info & half & Htyped & Hcompressed & Hbits & Hq & Hf & Hrd).
  exists info, half.
  split; [exact Htyped|]. split; [exact Hcompressed|]. split; [exact Hbits|].
  apply (scalar_rvc_c_addi_field_certificate half (rvc_imm6 half) (bv_extract 7 5 half)).
  - exact (rvc_ci_fields_intro half (bv_extract 7 5 half) Hq Hf eq_refl).
  - intros Heq. apply Hrd. exact (f_equal (fun r => match r with ST.Regidx bits => bits end) Heq).
Qed.

End ObservedCAddi.

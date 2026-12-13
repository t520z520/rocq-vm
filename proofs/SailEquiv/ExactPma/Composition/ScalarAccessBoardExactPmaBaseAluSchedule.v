(** * Admit base ALU retirement from the active instruction metadata *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  DecodedBaseALU RvcBaseHalfwordFamilies ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaObservedBaseAlu.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Lemma scalar_exact_board_active_success_observes_retirement step_no s mem waiting trace info :
  sail_macro_observation handle step_no false (ST.HART_ACTIVE tt) s mem waiting trace
    (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired.
Proof.
  intro Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  unfold sail_macro_observes_hart_outcome.
  change (exists observed,
    sail_macro_observation handle step_no false
      (ST.register_lookup SailPostlude.sail_hart_state_reg s) s mem waiting trace observed /\
    sail_architectural_outcome (ST.register_lookup SailPostlude.sail_hart_state_reg s)
      (smo_raw_step observed) = Some HRetired).
  rewrite Hactive.
  exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
    (ST.Step_Execute (ST.Retire_Success tt, info))).
  split; [exact Htyped|reflexivity].
Qed.

Section ObservedBaseAlu.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_observed_base_alu_input i s mem : Prop :=
  input_exit_wait i = false /\
  macro_ticks_once i /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info c rd,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = encode_base_alu c rd.

Theorem scalar_exact_board_observed_base_alu_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_base_alu_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & c & rd & Htyped & Hcompressed & Hbits).
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock i s (board_memory sys) waiting final final_mem trace
    Hexit Htick Hrun) as Hfixed.
  rewrite <- Hactive in Htyped.
  destruct (scalar_exact_board_reachable_observed_base_alu_retires
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    info c rd Hinvariant Hfixed Hretired Htyped Hcompressed Hbits)
    as (fetch_txns & tlb & ic & _ & Hlabel & Hclock & Hnext & _ & Hmemory & Hcontrols).
  set (retired := set_sbuf (retire_base_alu h c rd tlb ic 4) []).
  set (sys' := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys))).
  exists sys', retired, (mkHartMacroObservation HRetired fetch_txns).
  split; [exact Hmemory|].
  constructor; [exact Hlabel| |exact Hclock|exact Hnext|exact Hcontrols].
  now rewrite Hexit.
Qed.

End ObservedBaseAlu.

(** * Give field-certified compressed ALU retirement an exact RAM label *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  RvcAddiComposition ScalarAccessBoardDispatchRvcAluCoverage ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaBaseAluSchedule ScalarAccessBoardExactPmaObservedRvcAlu.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ObservedRvcAlu.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_observed_rvc_alu_input i s mem : Prop :=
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
      scalar_rvc_alu_field_coverage half.

Theorem scalar_exact_board_observed_rvc_alu_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_rvc_alu_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & half & Htyped & Hcompressed & Hbits & Hcoverage).
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_observed_rvc_alu_retires
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    Hinvariant Hfixed Hretired)
    as (observed & word & fetch_txns & tlb & ic & body & rd & _ & _ & _ & _ &
      Hlabel & Hclock & Hnext & _ & Hmemory & Hcontrols).
  - intros other Hother. rewrite Hactive in Hother.
    pose proof (f_equal smo_raw_step (sail_macro_observation_unique handle
      (input_step_no i) false (fun _ => true) (ST.HART_ACTIVE tt)
      s (board_memory sys) waiting final final_mem trace waiting final final_mem trace
      Hfixed Hfixed _ _ Htyped Hother)) as Hsame.
    change (ST.Step_Execute (ST.Retire_Success tt, info) =
      ST.Step_Execute (ST.Retire_Success tt, other)) in Hsame.
    inversion Hsame; subst other. split; [exact Hcompressed|].
    intros other_half Hother_bits. rewrite Hbits in Hother_bits.
    assert (Hequal : half = other_half).
    { apply bv_eq. apply (f_equal bv_unsigned) in Hother_bits.
      now rewrite !bv_zero_extend_unsigned in Hother_bits by lia. }
    now subst other_half.
  - set (retired := set_sbuf (retire_rvc_body h body rd tlb ic) []).
    set (sys' := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys))).
    exists sys', retired, (mkHartMacroObservation HRetired fetch_txns).
    split; [exact Hmemory|].
    constructor; [exact Hlabel| |exact Hclock|exact Hnext|exact Hcontrols].
    now rewrite Hexit.
Qed.

End ObservedRvcAlu.

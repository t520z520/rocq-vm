(** * Admit multiply and divide retirement from the active instruction metadata *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  ScalarAccessBoardDispatchMulDiv ScalarAccessMulDivRawDecode ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaBaseAluSchedule ScalarAccessBoardExactPmaObservedMulDiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ObservedMulDiv.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_observed_mul_div_input i s mem : Prop :=
  input_exit_wait i = false /\
  macro_ticks_once i /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info instruction rd,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = encode_board_mul_div instruction rd /\
      mul_div_decoded_ok instruction.

Theorem scalar_exact_board_observed_mul_div_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_mul_div_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & instruction & rd & Htyped & Hcompressed & Hbits & Hvalid).
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock i s (board_memory sys) waiting final final_mem trace
    Hexit Htick Hrun) as Hfixed.
  rewrite <- Hactive in Htyped.
  destruct (scalar_exact_board_reachable_observed_mul_div_retires
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    info instruction rd Hinvariant Hfixed Hretired Htyped Hcompressed Hbits Hvalid)
    as (fetch_txns & tlb & ic & _ & Hlabel & Hclock & Hnext & _ & Hmemory & Hcontrols).
  set (writeback := write_xreg (set_icache (set_tlb h tlb) ic) rd (mul_div_value instruction h)).
  set (retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys))).
  exists sys', retired, (mkHartMacroObservation HRetired fetch_txns).
  split; [exact Hmemory|].
  constructor; [exact Hlabel| |exact Hclock|exact Hnext|exact Hcontrols].
  now rewrite Hexit.
Qed.

Definition scalar_exact_board_raw_mul_div_input i s mem : Prop :=
  input_exit_wait i = false /\
  macro_ticks_once i /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      let raw := ST.instr_info_instbits info in
      let selector := bv_unsigned (bv_extract 12 3 raw) in
      ST.instr_info_compressed info = false /\
      bv_extract 25 7 raw = Z_to_bv 7 1 /\
      (bv_extract 0 7 raw = Z_to_bv 7 0x33 \/
       (bv_extract 0 7 raw = Z_to_bv 7 0x3b /\ (selector = 0 \/ 4 <= selector))).

Theorem scalar_exact_board_raw_mul_div_is_observed i s mem :
  scalar_exact_board_raw_mul_div_input i s mem ->
  scalar_exact_board_observed_mul_div_input i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  split; [exact Hexit|]. split; [exact Htick|].
  intros waiting final final_mem trace Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun)
    as (info & Htyped & Hcompressed & Hf7 & Hopcode).
  set (raw := ST.instr_info_instbits info) in *.
  assert (Hencoded : exists instruction rd,
    raw = encode_board_mul_div instruction rd /\ mul_div_decoded_ok instruction).
  { destruct Hopcode as [Hbase | (Hword & Hselector)].
    - exact (scalar_rv64m_raw_encoding raw Hbase Hf7).
    - exact (scalar_rv64m_word_raw_encoding raw Hword Hf7 Hselector). }
  destruct Hencoded as (instruction & rd & Hbits & Hvalid).
  exists info, instruction, rd. exact (conj Htyped (conj Hcompressed (conj Hbits Hvalid))).
Qed.

Theorem scalar_exact_board_raw_mul_div_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_raw_mul_div_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  exact (scalar_exact_board_observed_mul_div_outcome_matcher i sys h s waiting final final_mem trace
    Hinvariant Hpmm (scalar_exact_board_raw_mul_div_is_observed i s _ Hadmit) Hrun).
Qed.

End ObservedMulDiv.

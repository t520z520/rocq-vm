(** * Admit LUI and AUIPC retirement from the active instruction metadata *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  DecodeEquiv_Upper ExecEquiv_Upper ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaBaseAluSchedule ScalarAccessBoardExactPmaObservedUpper.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ObservedUpper.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_observed_upper_input i s mem : Prop :=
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
      ST.instr_info_compressed info = false /\
      let opcode := bv_extract 0 7 (ST.instr_info_instbits info) in
      opcode = uop_opcode ST.LUI \/ opcode = uop_opcode ST.AUIPC.

Theorem scalar_exact_board_observed_upper_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_upper_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & Htyped & Hcompressed & Hbits).
  assert (Hupper : exists op, bv_extract 0 7 (ST.instr_info_instbits info) = uop_opcode op).
  { destruct Hbits as [Hbits | Hbits]; [exists ST.LUI | exists ST.AUIPC]; assumption. }
  destruct Hupper as (op & Hopcode).
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock i s (board_memory sys) waiting final final_mem trace
    Hexit Htick Hrun) as Hfixed.
  rewrite <- Hactive in Htyped.
  destruct (scalar_exact_board_reachable_observed_upper_retires
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    info op Hinvariant Hfixed Hretired Htyped Hcompressed Hopcode)
    as (fetch_txns & tlb & ic & _ & Hlabel & Hclock & Hnext & _ & Hmemory & Hcontrols).
  set (raw := ST.instr_info_instbits info).
  set (writeback := write_xreg (set_icache (set_tlb h tlb) ic)
    (bv_extract 7 5 raw) (upper_result h (bv_extract 12 20 raw) op)).
  set (retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys))).
  exists sys', retired, (mkHartMacroObservation HRetired fetch_txns).
  split; [exact Hmemory|].
  constructor; [exact Hlabel| |exact Hclock|exact Hnext|exact Hcontrols].
  now rewrite Hexit.
Qed.

End ObservedUpper.

(** * Exact-board replay of byte and halfword floating memory encodings *)
From Stdlib Require Import Bool ZArith.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv
  MachineRegisterEquiv PCBridge MacroSchedule SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessFpLoadExecution ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaObservedIllegalDecodeOrFpDisabled
  ScalarAccessFpMemoryDisabledDecode.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_exact_board_observed_fp_narrow_memory_illegal_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info (half : bool),
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Illegal_Instruction tt, info))) /\
      ST.instr_info_compressed info = false /\
      (bv_extract 0 7 (ST.instr_info_instbits info) = Z_to_bv 7 0x07 \/
       bv_extract 0 7 (ST.instr_info_instbits info) = Z_to_bv 7 0x27) /\
      bv_extract 12 3 (ST.instr_info_instbits info) = Z_to_bv 3 (if half then 1 else 0).

Local Lemma scalar_decode_fp_narrow_memory_source (word : word32) (half : bool) :
  (bv_extract 0 7 word = Z_to_bv 7 0x07 \/
   bv_extract 0 7 word = Z_to_bv 7 0x27) ->
  bv_extract 12 3 word = Z_to_bv 3 (if half then 1 else 0) ->
  decode32 word = None.
Proof.
  intros Hopcode Hwidth.
  unfold decode32. cbn beta zeta.
  destruct Hopcode as [Hopcode | Hopcode]; rewrite Hopcode; cbn beta iota zeta;
  rewrite Hwidth; destruct half; reflexivity.
Qed.

Theorem scalar_exact_board_observed_fp_narrow_memory_illegal_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_fp_narrow_memory_illegal_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & half & Htyped & Hcompressed & Hopcode & Hwidth).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  destruct (scalar_exact_board_reachable_observed_base_illegal_decode_or_fp_disabled_round_with_controls
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info
    Hinvariant Hrun Htyped Hcompressed
    ltac:(intros word Heq; rewrite Heq in Hopcode, Hwidth; split;
      [left; exact (scalar_decode_fp_narrow_memory_source word half Hopcode Hwidth)
      | intros fetched tlb ic Hhart Hmisa;
        destruct Hopcode as [Hopcode | Hopcode];
        [rewrite (scalar_sail_decode_fp_load_narrow _ _ Hopcode Hwidth)
        |rewrite (scalar_sail_decode_fp_store_narrow _ _ Hopcode Hwidth)];
        exists nil; constructor]))
    as (word & fetch_txns & tlb & ic & sys' & h' & _ & _ & Hlabel & Hclock & Hnext & Hmem & Hobserve & Hcontrols).
  exists sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcIllegalInstr)
    (zext64 word)) fetch_txns).
  split; [exact Hmem|]. constructor.
  - exact Hlabel.
  - now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.

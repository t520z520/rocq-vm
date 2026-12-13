(** * A concrete reserved opcode admitted by observed base-illegal replay *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailScalarPhysicalBus MacroSchedule ScalarAccessBoardExactPmaObservedBaseIllegal.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition handle := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000).

Definition scalar_reserved_base_word : word32 := Z_to_bv 32 0x6b.

Lemma scalar_reserved_base_source_decode : decode32 scalar_reserved_base_word = None.
Proof. reflexivity. Qed.

Lemma scalar_reserved_base_sail_decode :
  Sail.ext_decode scalar_reserved_base_word = ST.returnM (ST.ILLEGAL scalar_reserved_base_word).
Proof. vm_compute. reflexivity. Qed.

Lemma scalar_exact_board_reserved_base_observation_admitted i s mem :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  (forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Illegal_Instruction tt, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = scalar_reserved_base_word) ->
  scalar_exact_board_observed_base_illegal_input i s mem.
Proof.
  intros initial Hexit Htick Hobserve.
  split; [exact Hexit|]. split; [exact Htick|].
  intros waiting final final_mem trace Hrun.
  destruct (Hobserve waiting final final_mem trace Hrun)
    as (info & Htyped & Hcompressed & Hraw).
  exists info. split; [exact Htyped|]. split; [exact Hcompressed|].
  intros word Hword. rewrite Hraw in Hword. subst word.
  split; [exact scalar_reserved_base_source_decode|].
  intros fetched _. rewrite scalar_reserved_base_sail_decode.
  exists nil. constructor.
Qed.

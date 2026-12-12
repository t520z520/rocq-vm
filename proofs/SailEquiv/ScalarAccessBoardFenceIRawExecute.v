(** * A raw FENCE.I instruction emits exactly one instruction barrier on the board *)
From Stdlib Require Import List.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailScalarPhysicalBus
  ScalarAccessBoardFenceIEncoding ScalarAccessBoardFenceIFieldsDecode
  ScalarAccessBoardFenceIDecodeComplete
  ScalarAccessBoardFenceIGeneratedDecode.

Import ListNotations.

Lemma sail_scalar_execute_fencei_fields board s mem imm rs rd :
  sail_run (sail_scalar_physical_effects board)
    (Sail.execute (scalar_fencei_fields_instruction imm rs rd))
    (s, mem) Sail.RETIRE_SUCCESS (s, mem)
    [SI.IEvent (SI.Barrier ST.Barrier_RISCV_i) tt].
Proof.
  change (Sail.execute (scalar_fencei_fields_instruction imm rs rd)) with
    (Sail.execute_FENCEI imm (ST.Regidx rs) (ST.Regidx rd)).
  unfold Sail.execute_FENCEI, ST.Defs.sail_barrier.
  econstructor; [reflexivity | constructor].
Qed.

Theorem sail_scalar_decode_execute_fencei_raw board s mem raw :
  decode32 raw = Some I_FenceI ->
  sail_run (sail_scalar_physical_effects board)
    (ST.Defs.bind (Sail.ext_decode raw) Sail.execute)
    (s, mem) Sail.RETIRE_SUCCESS (s, mem)
    [SI.IEvent (SI.Barrier ST.Barrier_RISCV_i) tt].
Proof.
  intro Hdecode.
  pose proof (proj1 (scalar_fencei_source_decode_iff_fields raw) Hdecode) as Hraw.
  rewrite Hraw, scalar_fencei_generated_fields_decode.
  cbn beta iota zeta.
  apply sail_scalar_execute_fencei_fields.
Qed.

Corollary sail_scalar_decode_execute_fencei_raw_result board s mem raw result final trace :
  decode32 raw = Some I_FenceI ->
  sail_run (sail_scalar_physical_effects board)
    (ST.Defs.bind (Sail.ext_decode raw) Sail.execute)
    (s, mem) result final trace ->
  result = Sail.RETIRE_SUCCESS /\ final = (s, mem) /\
  trace = [SI.IEvent (SI.Barrier ST.Barrier_RISCV_i) tt].
Proof.
  intros Hdecode Hrun.
  exact (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun
    (sail_scalar_decode_execute_fencei_raw board s mem raw Hdecode)).
Qed.

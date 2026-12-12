(** * Generated FENCE.I decode and execution from the source word decoder *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIGeneratedDecode.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailScalarPhysicalBus
  ScalarAccessBoardFenceIFieldsDecode ScalarAccessBoardFenceIDecodeCompleteFocused.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_fencei_decode_execute_from_source raw :
  decode32 raw = Some I_FenceI ->
  exists instruction,
    Sail.ext_decode raw = ST.returnM instruction /\
    forall board s mem, exists trace,
      sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
        (s, mem) Sail.RETIRE_SUCCESS (s, mem) trace.
Proof.
  intro Hsource.
  pose proof (proj1 (scalar_fencei_source_decode_iff_fields_focused raw) Hsource)
    as Hword.
  set (imm := bv_extract 20 12 raw).
  set (rs := bv_extract 15 5 raw).
  set (rd := bv_extract 7 5 raw).
  exists (scalar_fencei_fields_instruction imm rs rd). split.
  - change (raw = scalar_fencei_fields_word imm rs rd) in Hword.
    rewrite (f_equal Sail.ext_decode Hword).
    apply scalar_fencei_generated_fields_decode.
  - intros board s mem.
    exists [SI.IEvent (SI.Barrier ST.Barrier_RISCV_i) tt].
    change (Sail.execute (scalar_fencei_fields_instruction imm rs rd)) with
      (Sail.execute_FENCEI imm (ST.Regidx rs) (ST.Regidx rd)).
    unfold Sail.execute_FENCEI, ST.Defs.sail_barrier.
    econstructor; [reflexivity | constructor].
Qed.

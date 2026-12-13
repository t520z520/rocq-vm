(** Concrete generated Sail decoder and FENCE.I executor profile, using the
    local no-MemComposition source inversion. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIGeneratedDecode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIDecodeCompleteFocusedNoMem.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIFieldsDecode ScalarAccessBoardFenceIEncoding SailScalarPhysicalBus.
Import ListNotations.

Theorem scalar_bare_fencei_sail_decode_profile_from_source raw :
  decode32 raw = Some I_FenceI ->
  exists sail_insn,
    Sail.ext_decode raw = ST.returnM sail_insn /\
    (forall b state memory, exists run_trace,
      sail_run (sail_scalar_physical_effects b) (Sail.execute sail_insn)
        (state, memory) Sail.RETIRE_SUCCESS (state, memory) run_trace).
Proof.
  intro Hsource.
  pose proof (proj1 (scalar_fencei_source_decode_iff_fields_focused raw) Hsource)
    as Hword.
  set (imm := bv_extract 20 12 raw).
  set (rs := bv_extract 15 5 raw).
  set (rd := bv_extract 7 5 raw).
  exists (scalar_fencei_fields_instruction imm rs rd). split.
  - change (raw = scalar_fencei_fields_word imm rs rd) in Hword.
    rewrite Hword. apply scalar_fencei_generated_fields_decode.
  - intros b state memory.
    exists [SI.IEvent (SI.Barrier ST.Barrier_RISCV_i) tt].
    change (Sail.execute (scalar_fencei_fields_instruction imm rs rd)) with
      (Sail.execute_FENCEI imm (ST.Regidx rs) (ST.Regidx rd)).
    unfold Sail.execute_FENCEI, ST.Defs.sail_barrier.
    econstructor; [reflexivity | constructor].
Qed.

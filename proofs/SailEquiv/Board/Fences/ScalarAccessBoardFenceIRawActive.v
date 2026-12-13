(** * Active scalar execution of a raw FENCE.I instruction *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailScalarPhysicalBus
  ClockBridge PCBridge ActiveOpImm ScalarAccessActiveLoad
  ScalarAccessBoardFenceIFieldsDecode
  ScalarAccessBoardFenceIEncoding ScalarAccessBoardFenceIDecodeComplete
  ScalarAccessBoardFenceIGeneratedDecode ScalarAccessBoardFenceIRawExecute.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_scalar_run_hart_active_fencei_raw board step_no s mem raw fetched
    reentrant t_irq t_reenter t_fetch :
  let effects := sail_scalar_physical_effects board in
  let instruction := scalar_fencei_fields_instruction
    (bv_extract 20 12 raw) (bv_extract 15 5 raw) (bv_extract 7 5 raw) in
  decode32 raw = Some I_FenceI ->
  sail_run effects (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_irq ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (s, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  exists trace,
    sail_run effects (Sail.run_hart_active step_no) (s, mem)
      (ST.Step_Execute (Sail.RETIRE_SUCCESS,
        active_base_instruction_info s raw instruction reentrant))
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), mem) trace.
Proof.
  intros effects instruction Hsource Hirq Hreenter Hfetch Help.
  pose proof (proj1 (scalar_fencei_source_decode_iff_fields raw) Hsource) as Hword.
  assert (Hdecode : sail_run effects (Sail.ext_decode raw)
      (fetched, mem) instruction (fetched, mem) []).
  { assert (Hdecoded : Sail.ext_decode raw = ST.returnM instruction).
    { transitivity (Sail.ext_decode (scalar_fencei_fields_word
        (bv_extract 20 12 raw) (bv_extract 15 5 raw) (bv_extract 7 5 raw))).
      - exact (f_equal Sail.ext_decode Hword).
      - apply scalar_fencei_generated_fields_decode. }
    rewrite Hdecoded. constructor. }
  assert (Hexec : sail_run effects (Sail.execute instruction)
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), mem)
      Sail.RETIRE_SUCCESS
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), mem)
      [SI.IEvent (SI.Barrier ST.Barrier_RISCV_i) tt]).
  { unfold instruction. apply sail_scalar_execute_fencei_fields. }
  exact (sail_run_hart_active_scalar_base effects
    ltac:(intros T e [regs memory]; reflexivity)
    ltac:(intros; reflexivity) ltac:(intros; reflexivity)
    s mem fetched mem fetched mem
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)) mem
    step_no raw instruction reentrant t_irq t_reenter t_fetch []
    [SI.IEvent (SI.Barrier ST.Barrier_RISCV_i) tt]
    (outcome := Sail.RETIRE_SUCCESS) Hirq Hreenter Hfetch Hdecode Help I Hexec).
Qed.

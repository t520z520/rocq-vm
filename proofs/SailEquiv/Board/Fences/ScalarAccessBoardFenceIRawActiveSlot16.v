(** * Slot-16-safe active execution of a fetched raw FENCE.I *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailScalarPhysicalBus
  ActiveOpImm PCBridge ClockBridge ScalarAccessInterruptSlot16Trace
  ScalarAccessBoardFenceIDecodeComplete
  ScalarAccessBoardFenceIFieldsDecode ScalarAccessBoardFenceIGeneratedDecode
  ScalarAccessBoardFenceIRawExecute ScalarAccessActiveBaseSlot16Trace
  ScalarAccessPmpSlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_scalar_fencei_raw_active_slot16_safe_run board step_no s mem
    raw fetched reentrant t_dispatch t_reenter t_fetch :
  let imm := bv_extract 20 12 raw in
  let rs := bv_extract 15 5 raw in
  let rd := bv_extract 7 5 raw in
  decode32 raw = Some I_FenceI ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_dispatch ->
  Forall scalar_pmp_slot16_event_safe t_dispatch ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
    (s, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  Forall scalar_pmp_slot16_event_safe t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.run_hart_active step_no) (s, mem)
    (ST.Step_Execute
      (ST.Retire_Success tt,
       active_base_instruction_info s raw (scalar_fencei_fields_instruction imm rs rd) reentrant))
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), mem)
    trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros imm rs rd Hsource Hdispatch Hsafe_dispatch Hreenter Hfetch Hsafe_fetch Help.
  pose proof (proj1 (scalar_fencei_source_decode_iff_fields raw) Hsource) as Hraw.
  change (raw = scalar_fencei_fields_word imm rs rd) in Hraw.
  pose proof (sail_scalar_breakpoint_reentrance_slot16_safe_trace _ _ _ _ _ _ _ Hreenter)
    as Hsafe_reenter.
  set (instruction := scalar_fencei_fields_instruction imm rs rd).
  assert (Hdecode_eq : Sail.ext_decode raw = ST.returnM instruction).
  { rewrite (f_equal Sail.ext_decode Hraw). apply scalar_fencei_generated_fields_decode. }
  assert (Hdecode : sail_run (sail_scalar_physical_effects board)
      (Sail.ext_decode raw) (fetched, mem) instruction (fetched, mem) []).
  { rewrite Hdecode_eq. constructor. }
  set (execution := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  pose proof (sail_scalar_execute_fencei_fields board execution mem imm rs rd) as Hexec.
  exact (sail_run_hart_active_scalar_base_slot16_safe
    (sail_scalar_physical_effects board)
    ltac:(intros T e [regs memory]; reflexivity)
    ltac:(reflexivity) ltac:(reflexivity)
    s mem fetched mem fetched mem execution mem step_no raw instruction
    reentrant t_dispatch t_reenter t_fetch []
    [SI.IEvent (SI.Barrier ST.Barrier_RISCV_i) tt]
    (outcome := ST.Retire_Success tt)
    Hdispatch Hreenter Hfetch Hdecode Help I Hexec
    Hsafe_dispatch Hsafe_reenter Hsafe_fetch ltac:(constructor)
    ltac:(repeat constructor)).
Qed.

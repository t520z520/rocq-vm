(** * Active base instruction trap and slot 16 safety for the reset test word *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Decode Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge ActiveOpImm
  ScalarAccessPmpSlot16Trace ScalarAccessActiveBaseSlot16Trace
  ScalarAccessInterruptSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_reserved_base_word_focused : word32 := Z_to_bv 32 0x6b.

Lemma scalar_reserved_base_sail_decode_focused :
  Sail.ext_decode scalar_reserved_base_word_focused =
    ST.returnM (ST.ILLEGAL scalar_reserved_base_word_focused).
Proof. vm_compute. reflexivity. Qed.

Lemma sail_scalar_pure_base_illegal_active_slot16_safe_run_focused
    board step_no s mem fetched raw reentrant t_dispatch t_reenter t_fetch :
  let effects := sail_scalar_physical_effects board in
  let priv := ST.register_lookup sail_priv_reg s in
  let instruction := ST.ILLEGAL raw in
  let execution := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  Sail.ext_decode raw = ST.returnM instruction ->
  sail_run effects (Sail.dispatchInterrupt priv) (s, mem) None (s, mem) t_dispatch ->
  Forall scalar_pmp_slot16_event_safe t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint priv)
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (s, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  Forall scalar_pmp_slot16_event_safe t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  exists trace, sail_run effects (Sail.run_hart_active step_no)
    (s, mem)
    (ST.Step_Execute
      (ST.Illegal_Instruction tt,
       active_base_instruction_info s raw instruction reentrant))
    (execution, mem) trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros effects priv instruction execution Hdecode_eq Hdispatch Hsafe_dispatch
    Hreenter Hfetch Hsafe_fetch Help.
  pose proof (sail_scalar_breakpoint_reentrance_slot16_safe_trace
    _ _ _ _ _ _ _ Hreenter) as Hsafe_reenter.
  assert (Hdecode : sail_run effects (Sail.ext_decode raw)
      (fetched, mem) instruction (fetched, mem) []).
  { rewrite Hdecode_eq. constructor. }
  assert (Hexec : sail_run effects (Sail.execute instruction)
      (execution, mem) (ST.Illegal_Instruction tt) (execution, mem) []).
  { change (sail_run effects (ST.returnM (ST.Illegal_Instruction tt))
      (execution, mem) (ST.Illegal_Instruction tt) (execution, mem) []). constructor. }
  exact (sail_run_hart_active_scalar_base_slot16_safe effects
    ltac:(intros T e [regs memory]; reflexivity)
    ltac:(reflexivity) ltac:(reflexivity)
    s mem fetched mem fetched mem execution mem step_no raw instruction
    reentrant t_dispatch t_reenter t_fetch [] []
    (outcome := ST.Illegal_Instruction tt)
    Hdispatch Hreenter Hfetch Hdecode Help I Hexec
    Hsafe_dispatch Hsafe_reenter Hsafe_fetch (Forall_nil _) (Forall_nil _)).
Qed.

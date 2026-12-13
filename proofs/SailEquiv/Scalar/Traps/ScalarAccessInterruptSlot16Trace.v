(** * Slot 16 event safety for dispatch and breakpoint reentrancy *)
From Stdlib Require Import List.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailIrqUpdate SailScalarPhysicalBus ScalarAccessPmpSlot16Trace.

Import ListNotations.

Theorem sail_scalar_breakpoint_reentrance_slot16_safe_trace board p s mem result final trace :
  sail_run (sail_scalar_physical_effects board)
    (Sail.prevent_reentrance ST.TA_Breakpoint p) (s, mem) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  rewrite prevent_reentrance_breakpoint_any.
  intro Hrun. inversion Hrun. constructor.
Qed.

Theorem sail_scalar_dispatch_from_pending_slot16_safe_trace board p s mem pending
    middle pending_trace result final trace :
  sail_run (sail_scalar_physical_effects board) (Sail.getPendingSet p)
    (s, mem) pending middle pending_trace ->
  Forall scalar_pmp_slot16_event_safe pending_trace ->
  sail_run (sail_scalar_physical_effects board) (Sail.dispatchInterrupt p)
    (s, mem) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hpending Hsafe Hrun.
  unfold Sail.dispatchInterrupt in Hrun.
  assert (Hexact : sail_run (sail_scalar_physical_effects board) (Sail.dispatchInterrupt p)
    (s, mem)
    (match pending with
     | None => None
     | Some (bits, target) =>
       match Sail.findPendingInterrupt bits with
       | None => None
       | Some interrupt => Some (interrupt, target)
       end
     end) middle (pending_trace ++ [])).
  { unfold Sail.dispatchInterrupt. eapply sail_run_bind; [exact Hpending|constructor]. }
  unfold Sail.dispatchInterrupt in Hexact.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexact) as (_ & _ & ->).
  now rewrite app_nil_r.
Qed.

Theorem sail_scalar_dispatch_mie_zero_slot16_safe_trace board p s mem result final trace :
  ST.register_lookup r_mie s = sail_zero64 ->
  sail_run (sail_scalar_physical_effects board) (Sail.dispatchInterrupt p)
    (s, mem) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hmie Hrun.
  assert (Hexact : exists pending_trace,
    sail_run (sail_scalar_physical_effects board) (Sail.getPendingSet p)
      (s, mem) None (s, mem) pending_trace /\ Forall scalar_pmp_slot16_event_safe pending_trace).
  { unfold Sail.getPendingSet. eexists. split.
    - eapply sail_run_bind with (v := ST.register_lookup r_mie s) (s1 := (s, mem)).
      { econstructor; [reflexivity|constructor]. }
      cbn beta. rewrite Hmie, zeros64_eq, eq_zero_true.
      cbn beta iota. constructor.
    - repeat constructor. }
  destruct Hexact as (pending_trace & Hpending & Hsafe).
  exact (sail_scalar_dispatch_from_pending_slot16_safe_trace board p s mem None (s, mem)
    pending_trace result final trace Hpending Hsafe Hrun).
Qed.

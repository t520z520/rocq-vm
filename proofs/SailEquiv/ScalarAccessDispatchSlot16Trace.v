(** * Slot 16 event safety for dispatch with all interrupts disabled *)
From Stdlib Require Import List.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate
  SailScalarPhysicalBus ScalarAccessPmpSlot16Trace.
Import ListNotations.

Lemma sail_scalar_dispatch_zero_mie_safe_run board p s mem :
  ST.register_lookup r_mie s = sail_zero64 ->
  exists trace, sail_run (sail_scalar_physical_effects board) (Sail.dispatchInterrupt p)
    (s, mem) None (s, mem) trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hmie.
  assert (Hpending : exists trace,
    sail_run (sail_scalar_physical_effects board) (Sail.getPendingSet p)
      (s, mem) None (s, mem) trace /\ Forall scalar_pmp_slot16_event_safe trace).
  { unfold Sail.getPendingSet. eexists. split.
    - eapply sail_run_bind with (v := ST.register_lookup r_mie s) (s1 := (s, mem)).
      { econstructor; [reflexivity|constructor]. }
      cbn beta. rewrite Hmie, zeros64_eq, eq_zero_true.
      cbn beta iota. constructor.
    - repeat constructor. }
  destruct Hpending as (pending & Hpending & Hsafe).
  exists (pending ++ []). split.
  - unfold Sail.dispatchInterrupt. eapply sail_run_bind; [exact Hpending|constructor].
  - now rewrite app_nil_r.
Qed.

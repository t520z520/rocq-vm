(** * Slot 16 event safety for generated exception control *)
From Stdlib Require Import List.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  ClockBridge PCBridge SailScalarPhysicalBus EcallEbreakEquiv_TrapDispatch
  ScalarAccessPmpSlot16Trace.

Import ListNotations.

Lemma sail_transform_exception_context_slot16_safe_trace board ctx info initial ctx' final trace :
  sail_run (sail_scalar_physical_effects board) (Sail.transform_exception_context ctx info)
    initial ctx' final trace ->
  ctx' = ctx /\ final = initial /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  rewrite transform_exception_context_no_h. intro Hrun.
  inversion Hrun; subst. repeat constructor.
Qed.

Lemma sail_scalar_set_next_pc_slot16_safe_run board mem s dest :
  exists trace, sail_run (sail_scalar_physical_effects board) (Sail.set_next_pc dest)
    (s, mem) tt (put_sail_nextpc s dest, mem) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  unfold Sail.set_next_pc. eexists. split.
  - econstructor; [reflexivity|constructor].
  - repeat constructor.
Qed.

Theorem sail_scalar_handle_exception_slot16_safe_run board ctx mem s handler dest trace :
  sail_run (sail_scalar_physical_effects board)
    (Sail.exception_handler (ST.register_lookup sail_priv_reg s) ctx (sail_pc s))
    (s, mem) dest (handler, mem) trace ->
  Forall scalar_pmp_slot16_event_safe trace ->
  exists full, sail_run (sail_scalar_physical_effects board) (Sail.handle_exception ctx)
    (s, mem) tt (put_sail_nextpc handler dest, mem) full /\
    Forall scalar_pmp_slot16_event_safe full.
Proof.
  intros Hhandler Hsafe.
  destruct (sail_scalar_set_next_pc_slot16_safe_run board mem handler dest)
    as (t_pc & Hpc & Hsafe_pc).
  unfold Sail.handle_exception. eexists. split.
  - eapply SailRunNext with (v := ST.register_lookup sail_priv_reg s); [reflexivity|].
    cbn beta. eapply SailRunNext with (v := sail_pc s); [reflexivity|].
    cbn beta. eapply sail_run_bind; [exact Hhandler|exact Hpc].
  - do 2 (constructor; [exact I|]).
    apply Forall_app. split; assumption.
Qed.

Corollary sail_scalar_handle_exception_slot16_safe_trace board ctx mem s handler dest trace
    outcome final actual :
  sail_run (sail_scalar_physical_effects board)
    (Sail.exception_handler (ST.register_lookup sail_priv_reg s) ctx (sail_pc s))
    (s, mem) dest (handler, mem) trace ->
  Forall scalar_pmp_slot16_event_safe trace ->
  sail_run (sail_scalar_physical_effects board) (Sail.handle_exception ctx)
    (s, mem) outcome final actual ->
  final = (put_sail_nextpc handler dest, mem) /\ Forall scalar_pmp_slot16_event_safe actual.
Proof.
  intros Hhandler Hsafe Hactual.
  destruct (sail_scalar_handle_exception_slot16_safe_run board ctx mem s handler dest trace
    Hhandler Hsafe) as (full & Hrun & Hsafe_full).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hrun) as (_ & Hfinal & ->).
  exact (conj Hfinal Hsafe_full).
Qed.

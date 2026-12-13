From Stdlib Require Import List Lia.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro.

(* A relational finite run gives the evaluator an exact fuel bound. This
   does not assert a global bound, or identify runs under different handlers. *)
Lemma sail_run_complete {S A} (handle : effect_handler_on S) (m : ST.M A)
    st v st' tr :
  sail_run handle m st v st' tr ->
  forall fuel, length tr < fuel -> run_sail fuel handle m st = inl (v, st', tr).
Proof.
  induction 1 as [|T oc k s0 answer s1 r s2 trace Hhandle Hrun IH];
    intros [|fuel] Hlen; cbn in Hlen; try lia.
  - reflexivity.
  - cbn [run_sail]. rewrite Hhandle. rewrite IH by lia. reflexivity.
Qed.

Theorem sail_run_deterministic {S A} (handle : effect_handler_on S) (m : ST.M A) st
    v1 st1 tr1 v2 st2 tr2 :
  sail_run handle m st v1 st1 tr1 ->
  sail_run handle m st v2 st2 tr2 ->
  v1 = v2 /\ st1 = st2 /\ tr1 = tr2.
Proof.
  intros H1 H2. set (fuel := Datatypes.S (length tr1 + length tr2)).
  assert (Hb1 : length tr1 < fuel) by (unfold fuel; lia).
  assert (Hb2 : length tr2 < fuel) by (unfold fuel; lia).
  pose proof (sail_run_complete _ _ _ _ _ _ H1 fuel Hb1) as E1.
  pose proof (sail_run_complete _ _ _ _ _ _ H2 fuel Hb2) as E2.
  rewrite E1 in E2. injection E2; auto.
Qed.

Corollary sail_macro_step_deterministic {B} (handle : effect_handler_on (ST.regstate * B))
    step_no exit_wait tick s b waiting1 s1 b1 tr1 waiting2 s2 b2 tr2 :
  sail_macro_step handle step_no exit_wait tick s b waiting1 s1 b1 tr1 ->
  sail_macro_step handle step_no exit_wait tick s b waiting2 s2 b2 tr2 ->
  waiting1 = waiting2 /\ s1 = s2 /\ b1 = b2 /\ tr1 = tr2.
Proof.
  intros H1 H2. destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ H1 H2)
    as [Hw [Hs Ht]].
  injection Hs; auto.
Qed.

From Stdlib Require Import List String.
From RocqVMProofs.SailEquiv Require Import SailBridge.

Import ListNotations.
Module SI := ST.Interface.

(* A bounded evaluator for concrete witnesses. The environment decides which
   effects to handle; None means unsupported, not an architectural fault. *)
Definition effect_handler_on (S : Type) :=
  forall A, SI.outcome (fun _ => ST.exception) A ->
    S -> option (A * S).

Definition effect_handler := effect_handler_on ST.regstate.

Inductive run_error :=
| OutOfFuel
| UnhandledEffect
| SailFailure (message : string).

Definition effect_error {A} (oc : SI.outcome (fun _ => ST.exception) A) :=
  match oc with
  | SI.GenericFail msg => SailFailure msg
  | _ => UnhandledEffect
  end.

Fixpoint run_sail {St A} (fuel : nat) (handle : effect_handler_on St)
    (m : ST.M A) (s : St) :
    (A * St * list (SI.iEvent (fun _ => ST.exception))) + run_error :=
  match fuel with
  | O => inr OutOfFuel
  | S n =>
      match m with
      | SI.Ret v => inl (v, s, [])
      | SI.Next oc k =>
          match handle _ oc s with
          | None => inr (effect_error oc)
          | Some (v, s1) =>
              match run_sail n handle (k v) s1 with
              | inr err => inr err
              | inl (r, s2, tr) => inl (r, s2, SI.IEvent oc v :: tr)
              end
          end
      end
  end.

Inductive sail_run {S} (handle : effect_handler_on S) {A} :
    ST.M A -> S -> A -> S ->
    list (SI.iEvent (fun _ => ST.exception)) -> Prop :=
| SailRunRet v s : sail_run handle (SI.Ret v) s v s []
| SailRunNext T (oc : SI.outcome _ T) k s v s1 r s2 tr :
    handle T oc s = Some (v, s1) ->
    sail_run handle (k v) s1 r s2 tr ->
    sail_run handle (SI.Next oc k) s r s2 (SI.IEvent oc v :: tr).

Lemma run_sail_sound {S A} fuel (handle : effect_handler_on S) (m : ST.M A) s r s' tr :
  run_sail fuel handle m s = inl (r, s', tr) ->
  sail_run handle m s r s' tr.
Proof.
  revert m s tr.
  induction fuel as [|n IH]; intros [v | T oc k] s tr Hr; cbn in Hr;
    try discriminate.
  - inversion Hr; constructor.
  - destruct (handle T oc s) as [[answer s1]|] eqn:Hhandle; try discriminate.
    destruct (run_sail n handle (k answer) s1) as [[[r1 s2] tr1]|] eqn:Hrun;
      try discriminate.
    inversion Hr; subst. econstructor; [exact Hhandle | now apply IH].
Qed.

Lemma sail_run_preserves {S A O} (project : S -> O) (handle : effect_handler_on S)
    (frame : forall T oc s v s',
      handle T oc s = Some (v, s') -> project s' = project s)
    (m : ST.M A) s v s' tr :
  sail_run handle m s v s' tr -> project s' = project s.
Proof.
  induction 1 as [|T oc k s0 answer s1 r s2 trace Hhandle Hrun IH].
  - reflexivity.
  - rewrite IH. eapply frame; exact Hhandle.
Qed.

Lemma sail_run_bind {S A B} (handle : effect_handler_on S)
    (m : ST.M A) (k : A -> ST.M B) s v s1 tr1 r s2 tr2 :
  sail_run handle m s v s1 tr1 ->
  sail_run handle (k v) s1 r s2 tr2 ->
  sail_run handle (ST.Defs.bind m k) s r s2 (tr1 ++ tr2).
Proof.
  intros Hrun. induction Hrun; intro Hk; [exact Hk|].
  econstructor; [eassumption | now apply IHHrun].
Qed.

(* Lift a computation to a larger state space using agreement on its
   successful effects only. The larger handler may handle extra effects. *)
Lemma sail_run_embed {S T A} (small : effect_handler_on S)
    (large : effect_handler_on T) (embed : S -> T)
    (agree : forall U oc s v s',
      small U oc s = Some (v, s') ->
      large U oc (embed s) = Some (v, embed s'))
    (m : ST.M A) s v s' tr :
  sail_run small m s v s' tr -> sail_run large m (embed s) v (embed s') tr.
Proof.
  induction 1 as [|U oc k s0 answer s1 r s2 trace Hhandle Hrun IH]; [constructor |].
  econstructor; [exact (agree _ _ _ _ _ Hhandle) | exact IH].
Qed.

Definition reject_effects {S} : effect_handler_on S := fun _ _ _ => None.

Definition observe_run {A S Tr O E} (observe : A -> S -> Tr -> option O)
    (run : (A * S * Tr) + E) :=
  match run with inl (r, s, tr) => observe r s tr | inr _ => None end.

Lemma observe_run_success {A S Tr O E} (observe : A -> S -> Tr -> option O)
    (run : (A * S * Tr) + E) obs :
  observe_run observe run = Some obs ->
  exists r s tr, run = inl (r, s, tr) /\ observe r s tr = Some obs.
Proof.
  destruct run as [[[r s] tr]|error]; [|discriminate].
  intros Hobs. exists r, s, tr. now split.
Qed.

Definition with_registers (fallback : effect_handler) : effect_handler :=
  fun A oc =>
    match oc in SI.outcome _ T return ST.regstate -> option (T * ST.regstate) with
    | SI.RegRead r _ => fun s => Some (ST.register_lookup r s, s)
    | SI.RegWrite r _ v => fun s => Some (tt, ST.register_set r v s)
    | eff => fallback _ eff
    end.

Definition with_registers_and_bus {B}
    (fallback : effect_handler_on (ST.regstate * B)) :
    effect_handler_on (ST.regstate * B) :=
  fun A oc =>
    match oc in SI.outcome _ T return _ -> option (T * (ST.regstate * B)) with
    | SI.RegRead r _ => fun '(s, b) => Some (ST.register_lookup r s, (s, b))
    | SI.RegWrite r _ v => fun '(s, b) => Some (tt, (ST.register_set r v s, b))
    | eff => fallback _ eff
    end.

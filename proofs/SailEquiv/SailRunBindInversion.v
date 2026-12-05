From Stdlib Require Import List Lia.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism.

Import ListNotations.

(* Recover the two actual typed subruns and their traces. Working through
   the finite interpreter avoids a dependent inversion on effect answers. *)
Lemma run_sail_bind_decompose {S A B} fuel (handle : effect_handler_on S)
    (m : ST.M A) (k : A -> ST.M B) start result final trace :
  run_sail fuel handle (ST.Defs.bind m k) start = inl (result, final, trace) ->
  exists arg middle before after,
    sail_run handle m start arg middle before /\
    sail_run handle (k arg) middle result final after /\
    trace = before ++ after.
Proof.
  revert m start trace.
  induction fuel as [|fuel IH]; intros m start trace Hrun.
  - discriminate.
  - destruct m as [arg | T oc next].
    + exists arg, start, [], trace. split; [constructor |].
      split; [eapply run_sail_sound; exact Hrun | reflexivity].
    + change ((match handle T oc start with
        | None => inr (effect_error oc)
        | Some (answer, mid) =>
            match run_sail fuel handle (ST.Defs.bind (next answer) k) mid with
            | inr e => inr e
            | inl (v, st, tail) => inl (v, st, SI.IEvent oc answer :: tail)
            end
        end) = inl (result, final, trace)) in Hrun.
      destruct (handle T oc start) as [[answer mid]|] eqn:Heffect; [|discriminate].
      destruct (run_sail fuel handle (ST.Defs.bind (next answer) k) mid)
        as [[[v st'] subtrace] | error] eqn:Hrest; [|discriminate].
      injection Hrun as <- <- <-.
      destruct (IH (next answer) mid subtrace Hrest)
        as (arg & middle & before & after & Hm & Hk & Htrace).
      exists arg, middle, (SI.IEvent oc answer :: before), after.
      split; [econstructor; eassumption |].
      split; [exact Hk | now rewrite Htrace].
Qed.

Theorem sail_run_bind_decompose {S A B} (handle : effect_handler_on S)
    (m : ST.M A) (k : A -> ST.M B) start result final trace :
  sail_run handle (ST.Defs.bind m k) start result final trace ->
  exists arg middle before after,
    sail_run handle m start arg middle before /\
    sail_run handle (k arg) middle result final after /\
    trace = before ++ after.
Proof.
  intro Hrun. apply (run_sail_bind_decompose (Datatypes.S (length trace))).
  apply sail_run_complete; [exact Hrun | lia].
Qed.

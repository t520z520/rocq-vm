(** * Recover a generated read prefix underneath Sail's early-return handler *)
From Stdlib Require Import List Program.Equality.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun.

Import ListNotations.

Lemma scalar_run_lift_then_catch_inversion {S A R} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (k : A -> ST.MR R R) s value final trace :
  sail_run handle (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.liftR m) k))
    s value final trace ->
  exists intermediate result prefix suffix,
    sail_run handle m s result intermediate prefix /\
    sail_run handle (ST.Defs.catch_early_return (k result)) intermediate value final suffix /\
    trace = prefix ++ suffix.
Proof.
  revert s value final trace.
  induction m as [result | X oc cont IH]; intros s value final trace Hrun.
  - change (sail_run handle (ST.Defs.catch_early_return (k result)) s value final trace) in Hrun.
    exists s, result, [], trace. split; [constructor|now split].
  - destruct oc; cbn [ST.Defs.catch_early_return ST.Defs.liftR ST.Defs.try_catch
      ST.Defs.bind ST.Interface.iMon_bind] in Hrun;
      dependent destruction Hrun.
    all: try solve [match goal with H : ?handler _ (SI.ExtraOutcome _) _ = _ |- _ =>
      rewrite no_extra in H; discriminate end].
    all: destruct (IH v _ _ _ _ Hrun) as (intermediate & result & prefix & suffix & Hm & Hk & Htrace).
    all: eexists intermediate, result, (_ :: prefix), suffix.
    all: split; [econstructor; eassumption|split; [exact Hk|now rewrite Htrace]].
Qed.

Lemma scalar_run_lift_then_catch2_inversion {S A B R} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (f : A -> ST.MR R B) (k : B -> ST.MR R R) s value final trace :
  sail_run handle (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.bind (ST.Defs.liftR m) f) k))
    s value final trace ->
  exists intermediate result prefix suffix,
    sail_run handle m s result intermediate prefix /\
    sail_run handle (ST.Defs.catch_early_return (ST.Defs.bind (f result) k)) intermediate value final suffix /\
    trace = prefix ++ suffix.
Proof.
  revert s value final trace.
  induction m as [result | X oc cont IH]; intros s value final trace Hrun.
  - change (sail_run handle (ST.Defs.catch_early_return (ST.Defs.bind (f result) k)) s value final trace) in Hrun.
    exists s, result, [], trace. split; [constructor|now split].
  - destruct oc; cbn [ST.Defs.catch_early_return ST.Defs.liftR ST.Defs.try_catch
      ST.Defs.bind ST.Interface.iMon_bind] in Hrun;
      dependent destruction Hrun.
    all: try solve [match goal with H : ?handler _ (SI.ExtraOutcome _) _ = _ |- _ =>
      rewrite no_extra in H; discriminate end].
    all: destruct (IH v _ _ _ _ Hrun) as (intermediate & result & prefix & suffix & Hm & Hk & Htrace).
    all: eexists intermediate, result, (_ :: prefix), suffix.
    all: split; [econstructor; eassumption|split; [exact Hk|now rewrite Htrace]].
Qed.

Lemma scalar_run_lift_then_catch3_inversion {S A B C R} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (f : A -> ST.MR R B) (g : B -> ST.MR R C) (k : C -> ST.MR R R) s value final trace :
  sail_run handle (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (ST.Defs.liftR m) f) g) k))
    s value final trace ->
  exists intermediate result prefix suffix,
    sail_run handle m s result intermediate prefix /\
    sail_run handle (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.bind (f result) g) k)) intermediate value final suffix /\
    trace = prefix ++ suffix.
Proof.
  revert s value final trace.
  induction m as [result | X oc cont IH]; intros s value final trace Hrun.
  - change (sail_run handle (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.bind (f result) g) k)) s value final trace) in Hrun.
    exists s, result, [], trace. split; [constructor|now split].
  - destruct oc; cbn [ST.Defs.catch_early_return ST.Defs.liftR ST.Defs.try_catch
      ST.Defs.bind ST.Interface.iMon_bind] in Hrun;
      dependent destruction Hrun.
    all: try solve [match goal with H : ?handler _ (SI.ExtraOutcome _) _ = _ |- _ =>
      rewrite no_extra in H; discriminate end].
    all: destruct (IH v _ _ _ _ Hrun) as (intermediate & result & prefix & suffix & Hm & Hk & Htrace).
    all: eexists intermediate, result, (_ :: prefix), suffix.
    all: split; [econstructor; eassumption|split; [exact Hk|now rewrite Htrace]].
Qed.

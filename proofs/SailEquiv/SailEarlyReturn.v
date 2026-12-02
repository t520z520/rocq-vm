From Stdlib Require Import List.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun.

(* A non-exceptional M run lifts under Sail's generated early-return
   handler. Do not silently resume an ExtraOutcome that the language's
   catch would otherwise intercept. *)
Lemma run_lift_then_catch {S A R} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (k : A -> ST.MR R R) s a sm tm r s' tk :
  sail_run handle m s a sm tm ->
  sail_run handle (ST.Defs.catch_early_return (k a)) sm r s' tk ->
  sail_run handle (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.liftR m) k))
    s r s' (tm ++ tk)%list.
Proof.
  induction 1 as [|T oc f st v sf result sr trace Hhandle Hrun IH]; intro Hk.
  - exact Hk.
  - destruct oc; try solve [rewrite no_extra in Hhandle; discriminate].
    all: cbn [ST.Defs.catch_early_return ST.Defs.liftR ST.Defs.try_catch
      ST.Defs.bind ST.Interface.iMon_bind].
    all: econstructor; [exact Hhandle | now apply IH].
Qed.

Lemma run_lift_then_catch2 {S A B R} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (f : A -> ST.MR R B) (k : B -> ST.MR R R) s a sm tm r s' tk :
  sail_run handle m s a sm tm ->
  sail_run handle (ST.Defs.catch_early_return (ST.Defs.bind (f a) k)) sm r s' tk ->
  sail_run handle (ST.Defs.catch_early_return
    (ST.Defs.bind (ST.Defs.bind (ST.Defs.liftR m) f) k)) s r s' (tm ++ tk)%list.
Proof.
  induction 1 as [|T oc g st v sf result sr trace Hhandle Hrun IH]; intro Hk.
  - exact Hk.
  - destruct oc; try solve [rewrite no_extra in Hhandle; discriminate].
    all: cbn [ST.Defs.catch_early_return ST.Defs.liftR ST.Defs.try_catch
      ST.Defs.bind ST.Interface.iMon_bind].
    all: econstructor; [exact Hhandle | now apply IH].
Qed.

Lemma mr_bind_return {A B R} (a : A) (k : A -> ST.MR R B) :
  ST.Defs.bind (ST.Defs.returnR R a) k = k a.
Proof. reflexivity. Qed.

Lemma run_lift_then_catch3 {S A B C R} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (f : A -> ST.MR R B) (g : B -> ST.MR R C) (k : C -> ST.MR R R)
    s a sm tm r s' tk :
  sail_run handle m s a sm tm ->
  sail_run handle (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.bind (f a) g) k))
    sm r s' tk ->
  sail_run handle (ST.Defs.catch_early_return
    (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (ST.Defs.liftR m) f) g) k))
    s r s' (tm ++ tk)%list.
Proof.
  induction 1 as [|T oc h st v sf result sr trace Hhandle Hrun IH]; intro Hk.
  - exact Hk.
  - destruct oc; try solve [rewrite no_extra in Hhandle; discriminate].
    all: cbn [ST.Defs.catch_early_return ST.Defs.liftR ST.Defs.try_catch
      ST.Defs.bind ST.Interface.iMon_bind].
    all: econstructor; [exact Hhandle | now apply IH].
Qed.

Lemma mr_bind_returnm {A B R} (a : A) (k : A -> ST.MR R B) :
  ST.Defs.bind (ST.Defs.returnm (E := (R + ST.exception)%type) a) k = k a.
Proof. reflexivity. Qed.

Lemma mr_seq_return {B R} (k : ST.MR R B) :
  ST.Defs.bind0 (ST.Defs.returnR R tt) k = k.
Proof. reflexivity. Qed.

Lemma mr_lift_return {A R} (x : A) :
  ST.Defs.liftR (R := R) (ST.returnM x) = ST.Defs.returnR R x.
Proof. reflexivity. Qed.

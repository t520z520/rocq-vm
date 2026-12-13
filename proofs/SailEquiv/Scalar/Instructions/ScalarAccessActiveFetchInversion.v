(** * Recover the actual fetch inside a scalar active step *)
From Stdlib Require Import List ZArith Program.Equality.
From SailStdpp Require Import Values Operators_mwords.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailEarlyReturn ClockBridge PCBridge ActiveOpImm MemComposition
  SailPhysicalBus SailScalarPhysicalBus SailIrqUpdate ScalarAccessEarlyReturnInversion.

Import ListNotations.
Open Scope Z_scope.

Local Ltac scalar_invert_active_prefix Hrun Hno_extra Hexpected :=
  let middle := fresh "middle" in
  let value := fresh "value" in
  let prefix := fresh "prefix" in
  let suffix := fresh "suffix" in
  let Hactual := fresh "Hactual_prefix" in
  let Hrest := fresh "Hrest" in
  let Htrace := fresh "Hconcat" in
  let Hvalue := fresh "Hvalue" in
  let Hmiddle := fresh "Hmiddle" in
  first [
    destruct (scalar_run_lift_then_catch_inversion _ Hno_extra _ _ _ _ _ _ Hrun)
      as (middle & value & prefix & suffix & Hactual & Hrest & Htrace)
  | destruct (scalar_run_lift_then_catch2_inversion _ Hno_extra _ _ _ _ _ _ _ Hrun)
      as (middle & value & prefix & suffix & Hactual & Hrest & Htrace) ];
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hexpected)
    as (Hvalue & Hmiddle & _);
  subst value middle;
  clear Hrun Htrace Hactual;
  rename Hrest into Hrun;
  cbn beta iota zeta in Hrun.

Local Ltac scalar_invert_active_reg Hrun Hno_extra :=
  lazymatch type of Hrun with
  | sail_run ?handle
      (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.liftR (ST.Defs.read_reg ?r)) _))
      (?regs, ?mem) _ _ _ =>
      let Hcanonical := fresh "Hcanonical" in
      assert (Hcanonical : exists tr, sail_run handle (ST.Defs.read_reg r)
        (regs, mem) (ST.register_lookup r regs) (regs, mem) tr)
        by (eexists; econstructor; [reflexivity|constructor]);
      let tr := fresh "tregister" in
      destruct Hcanonical as [tr Hcanonical];
      scalar_invert_active_prefix Hrun Hno_extra Hcanonical;
      clear Hcanonical
  end.

Theorem sail_scalar_run_hart_active_fetch_inversion bcfg step_no
    s mem t_irq observed final trace :
  let handle := sail_scalar_physical_effects bcfg in
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_irq ->
  sail_run handle (Sail.run_hart_active step_no) (s, mem) observed final trace ->
  exists fetched fetch_result t_fetch,
    sail_run handle (Sail.fetch tt) (s, mem) fetch_result fetched t_fetch.
Proof.
  intros handle Hirq Hrun.
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram]. reflexivity. }
  assert (Hreenter : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) false (s, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hvirtual : forall regs memory, exists tr, sail_run handle (Sail.inVirtualPrivilege tt)
    (regs, memory) (Sail.privLevel_is_virtual (ST.register_lookup sail_priv_reg regs))
    (regs, memory) tr).
  { intros regs memory. unfold Sail.inVirtualPrivilege, sail_priv_reg.
    eexists. econstructor; [reflexivity|constructor]. }
  unfold Sail.run_hart_active in Hrun.
  scalar_invert_active_reg Hrun Hno_extra.
  rewrite MemComposition.pending_trigger_disabled, mr_lift_return, mr_bind_return in Hrun.
  cbn beta iota zeta in Hrun. try rewrite mr_seq_return in Hrun.
  scalar_invert_active_reg Hrun Hno_extra.
  scalar_invert_active_prefix Hrun Hno_extra Hirq.
  try rewrite mr_seq_return in Hrun.
  scalar_invert_active_reg Hrun Hno_extra.
  scalar_invert_active_reg Hrun Hno_extra.
  destruct (Hvirtual s mem) as [tvirtual Hvirtual_before].
  scalar_invert_active_prefix Hrun Hno_extra Hvirtual_before.
  rewrite MemComposition.memory_trigger_before_disabled, mr_lift_return, mr_bind_return in Hrun.
  cbn beta iota zeta in Hrun. try rewrite mr_seq_return in Hrun.
  scalar_invert_active_reg Hrun Hno_extra.
  scalar_invert_active_prefix Hrun Hno_extra Hreenter.
  destruct (scalar_run_lift_then_catch_inversion handle Hno_extra _ _ _ _ _ _ Hrun)
    as (fetched & fetch_result & t_fetch & tail & Hfetch & _ & _).
  now exists fetched, fetch_result, t_fetch.
Qed.

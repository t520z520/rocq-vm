(** * Recover the actual interrupt dispatch of an active Sail step *)
From Stdlib Require Import List ZArith Program.Equality.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailEarlyReturn ClockBridge MemComposition SailScalarPhysicalBus
  ScalarAccessEarlyReturnInversion.

Theorem sail_scalar_active_dispatch_inversion board step_no s mem observed final trace :
  let handle := sail_scalar_physical_effects board in
  sail_run handle (Sail.run_hart_active step_no) (s, mem) observed final trace ->
  exists dispatch dispatched prefix,
    sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
      (s, mem) dispatch dispatched prefix /\
    match dispatch with
    | Some (irq, target) =>
        observed = ST.Step_Pending_Interrupt (irq, target) /\ final = dispatched
    | None => True
    end.
Proof.
  intros handle Hrun.
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram]. reflexivity. }
  assert (Hpriv : exists tp, sail_run handle (ST.Defs.read_reg sail_priv_reg)
    (s, mem) (ST.register_lookup sail_priv_reg s) (s, mem) tp).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpriv as [tp Hpriv].
  unfold Sail.run_hart_active in Hrun.
  destruct (scalar_run_lift_then_catch_inversion handle Hno_extra _ _ _ _ _ _ Hrun)
    as (priv_state & current & t_current & remainder & Hcurrent & Hnext & _).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcurrent Hpriv) as (-> & -> & _).
  cbn beta iota zeta in Hnext.
  rewrite MemComposition.pending_trigger_disabled, mr_lift_return, mr_bind_return in Hnext.
  cbn beta iota zeta in Hnext. try rewrite mr_seq_return in Hnext.
  destruct (scalar_run_lift_then_catch_inversion handle Hno_extra _ _ _ _ _ _ Hnext)
    as (again_state & again & t_again & after_again & Hagain & Hdispatch_prefix & _).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hagain Hpriv) as (-> & -> & _).
  cbn beta iota zeta in Hdispatch_prefix.
  destruct (scalar_run_lift_then_catch_inversion handle Hno_extra _ _ _ _ _ _ Hdispatch_prefix)
    as (dispatched & dispatch & prefix & tail & Hdispatch & Hrest & _).
  exists dispatch, dispatched, prefix. split; [exact Hdispatch|].
  destruct dispatch as [[irq target]|]; [|exact I].
  cbn beta iota zeta in Hrest. unfold ST.Defs.bind0 in Hrest.
  cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind] in Hrest.
  dependent destruction Hrest. split; reflexivity.
Qed.

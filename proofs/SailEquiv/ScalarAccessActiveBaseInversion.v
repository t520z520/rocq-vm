(** * Recover the actual base instruction execution after a matched fetch *)
From Stdlib Require Import List ZArith Program.Equality.
From SailStdpp Require Import Values Operators_mwords.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailEarlyReturn ClockBridge PCBridge ActiveOpImm MemComposition
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessEarlyReturnInversion.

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

Theorem sail_run_hart_active_matched_base_execution_inversion bcfg step_no
    s mem fetched fetched_mem decoded decoded_mem word instruction reentrant
    t_irq t_reenter t_fetch t_decode observed final trace :
  let handle := sail_scalar_physical_effects bcfg in
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run handle (Sail.fetch tt)
    (s, mem) (ST.F_Base word) (fetched, fetched_mem) t_fetch ->
  sail_run handle (Sail.ext_decode word)
    (fetched, fetched_mem) instruction (decoded, decoded_mem) t_decode ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) decoded = ('b"0") ->
  sail_run handle (Sail.run_hart_active step_no) (s, mem) observed final trace ->
  exists executed outcome t_exec,
    sail_run handle (Sail.execute instruction)
      (put_sail_nextpc decoded (@add_vec_int 64 (sail_pc decoded) 4), decoded_mem)
      outcome executed t_exec /\
    match outcome with
    | ST.ExecuteAs _ => True
    | _ => observed = ST.Step_Execute
          (outcome, active_base_instruction_info s word instruction reentrant) /\
        final = executed
    end.
Proof.
  intros handle Hirq Hreenter Hfetch Hdecode Help Hrun.
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram]. reflexivity. }
  assert (Hlanding : exists tr, sail_run handle (Sail.is_landing_pad_expected tt)
    (decoded, decoded_mem) false (decoded, decoded_mem) tr).
  { eexists. unfold Sail.is_landing_pad_expected.
    econstructor; [reflexivity|]. cbn beta. rewrite Help. constructor. }
  destruct Hlanding as [tlanding Hlanding].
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
  scalar_invert_active_prefix Hrun Hno_extra Hfetch.
  cbn [Sail.ext_fetch_hook Sail.sail_instr_announce Sail.fetch_callback] in Hrun.
  scalar_invert_active_reg Hrun Hno_extra.
  scalar_invert_active_reg Hrun Hno_extra.
  scalar_invert_active_reg Hrun Hno_extra.
  destruct (Hvirtual fetched fetched_mem) as [tvirtual_fetch Hvirtual_after].
  scalar_invert_active_prefix Hrun Hno_extra Hvirtual_after.
  rewrite MemComposition.memory_trigger_before_disabled, mr_lift_return, mr_bind_return in Hrun.
  cbn beta iota zeta in Hrun. try rewrite mr_seq_return in Hrun.
  scalar_invert_active_prefix Hrun Hno_extra Hdecode.
  cbn [Sail.get_config_print_instr] in Hrun. repeat rewrite mr_seq_return in Hrun.
  unfold ST.Defs.and_boolM in Hrun.
  scalar_invert_active_prefix Hrun Hno_extra Hlanding.
  rewrite mr_bind_returnm in Hrun. cbn beta iota zeta in Hrun.
  scalar_invert_active_reg Hrun Hno_extra.
  assert (Hnext : exists tr, sail_run handle
    (ST.Defs.write_reg (ST.R_bitvector_64 ST.nextPC) (@add_vec_int 64 (sail_pc decoded) 4))
    (decoded, decoded_mem) tt
    (put_sail_nextpc decoded (@add_vec_int 64 (sail_pc decoded) 4), decoded_mem) tr).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hnext as [tnext Hnext].
  scalar_invert_active_prefix Hrun Hno_extra Hnext.
  destruct (scalar_run_lift_then_catch_inversion _ Hno_extra _ _ _ _ _ _ Hrun)
    as (executed & outcome & t_exec & tail & Hexecute & Htail & _).
  exists executed, outcome, t_exec. split; [exact Hexecute|].
  destruct outcome; try exact I;
    cbn [ST.Defs.bind ST.Defs.catch_early_return ST.Interface.iMon_bind] in Htail;
    dependent destruction Htail; split; reflexivity.
Qed.

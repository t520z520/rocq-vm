(** * Recover the actual compressed redirect execution after its matched fetch *)
From Stdlib Require Import List ZArith Program.Equality.
From SailStdpp Require Import Values Operators_mwords.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailEarlyReturn ClockBridge PCBridge ActiveOpImm MemComposition
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessEarlyReturnInversion
  ScalarAccessPmaRangeComposition RvcAddiComposition JumpAlignment.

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

Theorem sail_run_hart_active_matched_rvc_redirect_execution_inversion bcfg step_no
    s mem fetched half instruction redirected reentrant
    t_dispatch t_reenter t_fetch observed final trace :
  let handle := sail_scalar_physical_effects bcfg in
  sail_misa_c_enabled fetched ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed half) fetched instruction fetched tr) ->
  Sail.execute instruction = ST.returnM (ST.ExecuteAs redirected) ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_dispatch ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run handle (Sail.fetch tt)
    (s, mem) (ST.F_RVC half) (fetched, mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  sail_run handle (Sail.run_hart_active step_no) (s, mem) observed final trace ->
  exists result t_exec,
    sail_run handle (Sail.execute redirected)
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2), mem) result final t_exec /\
    observed = ST.Step_Execute (result, active_rvc_redirect_info half s instruction redirected reentrant).
Proof.
  intros handle Hc (t_decode & Hdecode_regs) Hlower Hdispatch Hreenter Hfetch Help Hrun.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg mem _ _ _ _ _ _ Hdecode_regs) as Hdecode.
  destruct (sail_zca_check_runs reject_effects fetched Hc) as [t_zca Hzca_regs].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg mem _ _ _ _ _ _ Hzca_regs) as Hzca.
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram]. reflexivity. }
  assert (Hlanding : exists tr, sail_run handle (Sail.is_landing_pad_expected tt)
    (fetched, mem) false (fetched, mem) tr).
  { eexists. unfold Sail.is_landing_pad_expected.
    econstructor; [reflexivity|]. cbn beta. rewrite Help. constructor. }
  destruct Hlanding as [t_landing Hlanding].
  assert (Hvirtual : forall regs memory, exists tr, sail_run handle (Sail.inVirtualPrivilege tt)
    (regs, memory) (Sail.privLevel_is_virtual (ST.register_lookup sail_priv_reg regs))
    (regs, memory) tr).
  { intros regs memory. unfold Sail.inVirtualPrivilege, sail_priv_reg.
    eexists. econstructor; [reflexivity|constructor]. }
  set (entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2)).
  assert (Hnext : exists tr, sail_run handle
    (ST.Defs.write_reg (ST.R_bitvector_64 ST.nextPC) (@add_vec_int 64 (sail_pc fetched) 2))
    (fetched, mem) tt (entry, mem) tr).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hnext as [t_next Hnext].
  assert (Hexecute_as : sail_run handle (Sail.execute instruction)
    (entry, mem) (ST.ExecuteAs redirected) (entry, mem) []).
  { rewrite Hlower. constructor. }
  unfold Sail.run_hart_active in Hrun.
  scalar_invert_active_reg Hrun Hno_extra.
  rewrite MemComposition.pending_trigger_disabled, mr_lift_return, mr_bind_return in Hrun.
  cbn beta iota zeta in Hrun. try rewrite mr_seq_return in Hrun.
  scalar_invert_active_reg Hrun Hno_extra.
  scalar_invert_active_prefix Hrun Hno_extra Hdispatch.
  try rewrite mr_seq_return in Hrun.
  scalar_invert_active_reg Hrun Hno_extra.
  scalar_invert_active_reg Hrun Hno_extra.
  destruct (Hvirtual s mem) as [t_virtual_before Hvirtual_before].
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
  destruct (Hvirtual fetched mem) as [t_virtual_after Hvirtual_after].
  scalar_invert_active_prefix Hrun Hno_extra Hvirtual_after.
  rewrite MemComposition.memory_trigger_before_disabled, mr_lift_return, mr_bind_return in Hrun.
  cbn beta iota zeta in Hrun. try rewrite mr_seq_return in Hrun.
  scalar_invert_active_prefix Hrun Hno_extra Hdecode.
  cbn [Sail.get_config_print_instr] in Hrun. repeat rewrite mr_seq_return in Hrun.
  scalar_invert_active_prefix Hrun Hno_extra Hlanding.
  scalar_invert_active_prefix Hrun Hno_extra Hzca.
  scalar_invert_active_reg Hrun Hno_extra.
  scalar_invert_active_prefix Hrun Hno_extra Hnext.
  scalar_invert_active_prefix Hrun Hno_extra Hexecute_as.
  destruct (scalar_run_lift_then_catch2_inversion _ Hno_extra _ _ _ _ _ _ _ Hrun)
    as (executed & result & t_exec & tail & Hexecute & Htail & _).
  cbn [ST.Defs.bind ST.Defs.catch_early_return ST.Interface.iMon_bind] in Htail.
  dependent destruction Htail.
  exists result, t_exec. exact (conj Hexecute eq_refl).
Qed.

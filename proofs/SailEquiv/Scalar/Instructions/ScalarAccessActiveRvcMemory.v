(** * Compressed execute-as dispatch with a memory-changing body *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge JumpAlignment
  ScalarAccessPmaRangeComposition RvcAddiComposition MemComposition.

Import ListNotations.
Open Scope Z_scope.

Local Ltac scalar_rvc_no_extra :=
  intros T e st; destruct st as [registers memory]; reflexivity.

Local Ltac active_step H :=
  eapply run_lift_then_catch; [scalar_rvc_no_extra | exact H | cbn beta iota zeta].

Local Ltac active_reg :=
  eapply run_lift_then_catch; [scalar_rvc_no_extra |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Theorem sail_scalar_run_hart_active_rvc_redirect_memory board mem final_mem sampled fetched step_no half ins
    redirected result s_final reentrant t_irq t_reenter t_fetch t_redirect :
  let handle := sail_scalar_physical_effects board in
  sail_misa_c_enabled fetched ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed half) fetched ins fetched tr) ->
  Sail.execute ins = ST.returnM (ST.ExecuteAs redirected) ->
  sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_irq ->
  sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run handle (Sail.fetch tt)
    (sampled, mem) (ST.F_RVC half) (fetched, mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  sail_run handle
    (Sail.execute redirected)
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2), mem)
    result (s_final, final_mem) t_redirect ->
  exists tr, sail_run handle (Sail.run_hart_active step_no)
    (sampled, mem)
    (ST.Step_Execute (result, active_rvc_redirect_info half sampled ins redirected reentrant))
    (s_final, final_mem) tr.
Proof.
  intros handle Hc [td Hd] Hlower Hirq Hreenter Hfetch Help Hredirect.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hd)
    as Hdec.
  destruct (sail_zca_check_runs reject_effects fetched Hc) as [tz Hz].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hz)
    as Hzca.
  set (s_pc := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2)).
  assert (Hlanding : exists tr, sail_run handle
    (Sail.is_landing_pad_expected tt) (fetched, mem) false (fetched, mem) tr).
  { eexists. unfold Sail.is_landing_pad_expected.
    econstructor; [reflexivity |]. cbn beta. rewrite Help. constructor. }
  destruct Hlanding as [tlp Hlp].
  assert (Hfirst : exists tp, sail_run handle
    (Sail.execute ins) (s_pc, mem) (ST.ExecuteAs redirected) (s_pc, mem) tp).
  { eexists. rewrite Hlower. apply SailRunRet. }
  destruct Hfirst as [tp Htp].
  unfold Sail.run_hart_active. eexists.
  active_reg.
  rewrite MemComposition.pending_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  active_reg. active_step Hirq.
  try rewrite mr_seq_return.
  active_reg. active_reg. unfold Sail.inVirtualPrivilege.
  active_reg.
  rewrite MemComposition.memory_trigger_before_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  active_reg. active_step Hreenter. active_step Hfetch.
  cbn [Sail.ext_fetch_hook Sail.sail_instr_announce Sail.fetch_callback].
  active_reg. active_reg. active_reg.
  unfold Sail.inVirtualPrivilege. active_reg.
  rewrite MemComposition.memory_trigger_before_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  active_step Hdec.
  cbn [Sail.get_config_print_instr]. repeat rewrite mr_seq_return.
  active_step Hlp.
  cbn beta iota zeta.
  active_step Hzca.
  cbn beta iota zeta.
  active_reg.
  eapply run_lift_then_catch2; [scalar_rvc_no_extra | |].
  { econstructor; [reflexivity | constructor]. }
  cbn beta iota zeta.
  active_step Htp.
  cbn beta iota zeta.
  eapply run_lift_then_catch2; [scalar_rvc_no_extra | exact Hredirect |].
  cbn beta iota zeta. constructor.
Qed.


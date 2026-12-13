(** * A generated rejected write fragment with exact virtual trap address *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailScalarPhysicalBus
  PCBridge ClockBridge MemComposition ScalarAccessExecuteStore ScalarAccessVirtualWrite
  ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad ScalarAccessTrapHandler
  ScalarAccessOrdinaryTrapHandler.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_clint_translated_store_value_fault_fragment
    board va pa fault target width (payload : mword (8 * width)) ai
    pre translated written mem_pre mem_post ttrans tea twrite taddr :
  let handle := sail_scalar_physical_effects board in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target in
  Sail.access_is_gva ai = false ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem_pre) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem_post) ttrans ->
  sail_run handle
    (Sail.mem_write_ea (ST.Physaddr pa) width (ST.AccessInfo_eff_privilege ai)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
    (translated, mem_post) (Values.Ok tt) (translated, mem_post) tea ->
  sail_run handle
    (Sail.mem_write_value (ST.Physaddr pa) width payload
      (ST.AccessInfo_eff_privilege ai) (ST.Store ST.Data) ST.PBMT_PMA false false false)
    (translated, mem_post) (Values.Err (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt)) (written, mem_post) twrite ->
  sail_run handle (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr fault))
    (written, mem_post) target (written, mem_post) taddr ->
  exists trace,
    sail_run handle
      (Sail.translate_and_write_value (ST.Virtaddr va) width payload (ST.Store ST.Data) ai false false false)
      (pre, mem_pre) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg written, context, sail_pc written)))
      (written, mem_post) trace.
Proof.
  intros handle context Hgva Htrans Hea Hwrite Haddr.
  set (current := ST.register_lookup sail_priv_reg written).
  set (outcome := ST.Trap (current, context, sail_pc written)).
  assert (Hcontext : Sail.mem_exception_context (ST.E_SAMO_Access_Fault tt) target ai = context)
    by exact (scalar_fault_mem_context false false target ai Hgva).
  assert (Herror : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) target ai) (written, mem_post) outcome (written, mem_post) ttrap).
  { unfold Sail.memory_exception, Sail.trap, outcome, current, sail_priv_reg, sail_pc.
    rewrite Hcontext. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Herror as (ttrap & Htrap).
  assert (Hfragment : sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) width payload
      (ST.Store ST.Data) ai false false false)
    (pre, mem_pre) (Values.Err outcome) (written, mem_post) (ttrans ++ tea ++ twrite ++ taddr ++ ttrap)).
  { unfold Sail.translate_and_write_value.
    eapply sail_run_bind; [exact Htrans|].
    cbn beta iota zeta.
    assert (Hand : forall m : ST.M bool,
      ST.Defs.and_boolM (ST.returnM false) m = ST.returnM false) by reflexivity.
    assert (Hbind : forall {A B} (a : A) (k : A -> ST.M B),
      ST.Defs.bind (ST.returnM a) k = k a) by reflexivity.
    rewrite Hand, Hbind. cbn beta iota.
    eapply sail_run_bind; [exact Hea|]. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hwrite|]. cbn beta iota zeta.
    eapply sail_run_bind; [exact Haddr|].
    rewrite <- (app_nil_r ttrap).
    eapply sail_run_bind; [exact Htrap|constructor]. }
  eexists. exact Hfragment.
Qed.

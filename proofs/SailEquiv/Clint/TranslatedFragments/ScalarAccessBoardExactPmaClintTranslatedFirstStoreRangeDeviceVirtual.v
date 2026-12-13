(** * A first-fragment MMIO value fault prevents the second page walk *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  PCBridge ClockBridge ScalarAccessOrdinaryTrapHandler ScalarAccessTrapHandler
  SailScalarPhysicalBus HartStateEquiv ScalarAccessExecuteStore ScalarAccessVirtualWrite
  ScalarAccessSourceGeometry ScalarAccessFaultAddress MemComposition
  ScalarAccessVirtualSplitStoreLowFault ScalarAccessMisalignedRam.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_vmem_write_addr_two_fragments_low_value_fault
    board va pa fault w first (source : word64) ai
    s translated before after tpage ttrans tea twrite taddress :
  let handle := sail_scalar_physical_effects board in
  let width := width_bytes_Z w in
  let target := scalar_fault_address va pa fault in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target in
  Sail.access_is_gva ai = false ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, before) true (s, before) tpage ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (s, before) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, after) ttrans ->
  sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) first (ST.AccessInfo_eff_privilege ai)
    (ST.Store ST.Data) ST.PBMT_PMA false false false)
    (translated, after) (Values.Ok tt) (translated, after) tea ->
  sail_run handle
    (Sail.mem_write_value (ST.Physaddr pa) first
      (scalar_virtual_store_piece width (scalar_store_payload w source) 0 first)
      (ST.AccessInfo_eff_privilege ai) (ST.Store ST.Data) ST.PBMT_PMA false false false)
    (translated, after) (Values.Err (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt))
    (translated, after) twrite ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, after) true (translated, after) taddress ->
  exists trace,
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width (scalar_store_payload w source)
        (ST.Store ST.Data) ai false false false)
      (s, before) (Values.Err
        (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated)))
      (translated, after) trace.
Proof.
  intros handle width target context Hgva Hlength Hsplit Hpage Htranslate Hea Hwrite Hfaultpage.
  pose proof (sail_scalar_fault_address_paged handle ai va pa fault (translated, after)
    taddress Hfaultpage) as Haddress.
  assert (Hcontext : Sail.mem_exception_context (ST.E_SAMO_Access_Fault tt) target ai = context)
    by exact (scalar_fault_mem_context false false target ai Hgva).
  assert (Htrap : exists trace, sail_run handle
    (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) target ai) (translated, after)
    (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated))
    (translated, after) trace).
  { unfold Sail.memory_exception, Sail.trap, sail_priv_reg, sail_pc. rewrite Hcontext.
    eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap as [ttrap Htrap].
  assert (Hfragment : sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) first (scalar_virtual_store_piece width (scalar_store_payload w source) 0 first)
      (ST.Store ST.Data) ai false false false)
    (s, before) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated))) (translated, after) (ttrans ++ tea ++ twrite ++ taddress ++ ttrap)).
  { unfold Sail.translate_and_write_value.
    eapply sail_run_bind; [exact Htranslate|].
    cbn beta iota zeta.
    assert (Hand : forall m : ST.M bool,
      ST.Defs.and_boolM (ST.returnM false) m = ST.returnM false) by reflexivity.
    assert (Hbind : forall {A B} (a : A) (k : A -> ST.M B),
      ST.Defs.bind (ST.returnM a) k = k a) by reflexivity.
    rewrite Hand, Hbind. cbn beta iota.
    eapply sail_run_bind; [exact Hea|]. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hwrite|]. cbn beta iota zeta.
    eapply sail_run_bind; [exact Haddress|].
    rewrite <- (app_nil_r ttrap).
    eapply sail_run_bind; [exact Htrap|constructor]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hread : exists trace,
    sail_run handle (ST.Defs.read_reg reg) (s, before) current (s, before) trace).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hread as [tread Hread].
  exists (tread ++ tpage ++ (ttrans ++ tea ++ twrite ++ taddress ++ ttrap)).
  exact (sail_vmem_write_addr_two_fragments_low_fault handle
    ltac:(intros T e [regs physical]; reflexivity) (ST.Virtaddr va) w ai first
    (scalar_store_payload w source) (s, before) (translated, after) current
    (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated))
    tread tpage (ttrans ++ tea ++ twrite ++ taddress ++ ttrap) Hlength Hread
    ltac:(apply MemComposition.memory_trigger_before_disabled)
    eq_refl Hsplit Hpage Hfragment).
Qed.

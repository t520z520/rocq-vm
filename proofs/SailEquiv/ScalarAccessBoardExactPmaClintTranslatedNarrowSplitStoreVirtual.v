(** * Paged virtual CLINT stores with a denied split announcement *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  PCBridge ClockBridge ScalarAccessOrdinaryTrapHandler ScalarAccessTrapHandler
  SailScalarPhysicalBus HartStateEquiv ScalarAccessExecuteStore ScalarAccessVirtualWrite
  ScalarAccessSourceGeometry ScalarAccessFaultAddress MemComposition.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_clint_translated_narrow_split_store_pmp_ea_fault
    board va pa fault w (source : word64) ai
    s translated before after tpage ttrans tea taddress :
  let handle := sail_scalar_physical_effects board in
  let width := width_bytes_Z w in
  let target := scalar_fault_address va pa fault in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target in
  Sail.access_is_gva ai = false ->
  scalar_virtual_ranges true va w = [(va, width_bytes w)] ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, before) true (s, before) tpage ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (s, before) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, after) ttrans ->
  sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) width (ST.AccessInfo_eff_privilege ai)
    (ST.Store ST.Data) ST.PBMT_PMA false false false)
    (translated, after) (Values.Err (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt))
    (translated, after) tea ->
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
  intros handle width target context Hgva Hranges Hpage Htranslate Hannounce Hfaultpage.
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
  pose proof (sail_translate_and_write_scalar_announce_fault handle va pa fault width
    (scalar_store_payload w source) ai ST.PBMT_PMA tt (ST.E_SAMO_Access_Fault tt) target _
    (s, before) (translated, after) (translated, after) (translated, after) (translated, after)
    ttrans tea taddress ttrap Htranslate Hannounce Haddress Htrap) as Hwrite.
  destruct (sail_scalar_virtual_ranges_agree va true w) as (first & second & Hsplit & Hplan).
  assert (Hsingle : (true && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite Hranges in Hplan.
    destruct (true && (0 <? second))%bool; [discriminate Hplan | reflexivity]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hread : exists trace,
    sail_run handle (ST.Defs.read_reg reg) (s, before) current (s, before) trace).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hread as [tread Hread].
  destruct (sail_vmem_write_addr_single_fragment handle
    ltac:(intros; destruct st; reflexivity) (ST.Virtaddr va) w ai (scalar_store_payload w source)
    (s, before) (translated, after) current true first second tread tpage
    (ttrans ++ tea ++ taddress ++ ttrap)
    Hread ltac:(apply MemComposition.memory_trigger_before_disabled)
    eq_refl Hsplit Hsingle Hpage Hwrite) as (trace & Hvirtual & _).
  now exists trace.
Qed.

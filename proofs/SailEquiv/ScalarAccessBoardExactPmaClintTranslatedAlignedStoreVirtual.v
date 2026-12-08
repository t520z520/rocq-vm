(** * Translated aligned CLINT store rejection, virtual *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailScalarPhysicalBus
  PCBridge ClockBridge MemComposition ScalarAccessExecuteStore ScalarAccessVirtualWrite
  ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad ScalarAccessTrapHandler
  ScalarAccessOrdinaryTrapHandler.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.

Local Definition handle := sail_scalar_physical_effects board.
Theorem scalar_exact_board_clint_translated_aligned_rejected_store_run
    pre translated mem_pre mem_post va pa w (source : word64) ai paged tpage ttrans tea twrite taddr :
  let width := width_bytes_Z w in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  is_aligned va w = true ->
  Sail.access_is_gva ai = false ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, mem_pre) paged (pre, mem_pre) tpage ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem_pre) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem_post) ttrans ->
  sail_run handle
    (Sail.mem_write_ea (ST.Physaddr pa) width (ST.AccessInfo_eff_privilege ai)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
    (translated, mem_post) (Values.Ok tt) (translated, mem_post) tea ->
  sail_run handle
    (Sail.mem_write_value (ST.Physaddr pa) width (scalar_store_payload w source)
      (ST.AccessInfo_eff_privilege ai) (ST.Store ST.Data) ST.PBMT_PMA false false false)
    (translated, mem_post) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (translated, mem_post) twrite ->
  sail_run handle (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr pa))
    (translated, mem_post) va (translated, mem_post) taddr ->
  exists trace,
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width (scalar_store_payload w source) (ST.Store ST.Data) ai false false false)
      (pre, mem_pre) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated)))
      (translated, mem_post) trace.
Proof.
  intros width context Halign Hgva Hpage Htrans Hea Hwrite Haddr.
  set (current := ST.register_lookup sail_priv_reg translated).
  set (outcome := ST.Trap (current, context, sail_pc translated)).
  assert (Hcontext : Sail.mem_exception_context (ST.E_SAMO_Access_Fault tt) va ai = context)
    by exact (scalar_fault_mem_context false false va ai Hgva).
  assert (Herror : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) va ai) (translated, mem_post) outcome (translated, mem_post) ttrap).
  { unfold Sail.memory_exception, Sail.trap, outcome, current, sail_priv_reg, sail_pc.
    rewrite Hcontext. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Herror as (ttrap & Htrap).
  assert (Hfragment : sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) width (scalar_store_payload w source)
      (ST.Store ST.Data) ai false false false)
    (pre, mem_pre) (Values.Err outcome) (translated, mem_post) (ttrans ++ tea ++ twrite ++ taddr ++ ttrap)).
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
  destruct (sail_scalar_virtual_ranges_agree va paged w) as (first & second & Hsplit & Hplan).
  assert (Hsingle : (paged && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite (scalar_virtual_ranges_aligned va w paged Halign) in Hplan.
    destruct (paged && (0 <? second))%bool; [discriminate Hplan | reflexivity]. }
  assert (Hpre : exists tpre, sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    (pre, mem_pre) (ST.register_lookup sail_priv_reg pre) (pre, mem_pre) tpre).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as (tpre & Hpre).
  destruct (sail_vmem_write_addr_single_fragment handle
    ltac:(intros T e [regs memory]; reflexivity) (ST.Virtaddr va) w ai (scalar_store_payload w source)
    (pre, mem_pre) (translated, mem_post) (ST.register_lookup sail_priv_reg pre) paged first second tpre tpage (ttrans ++ tea ++ twrite ++ taddr ++ ttrap)
    Hpre ltac:(apply MemComposition.memory_trigger_before_disabled)
    eq_refl Hsplit Hsingle Hpage Hfragment) as (trace & Hvirtual & _).
  exists trace. exact Hvirtual.
Qed.

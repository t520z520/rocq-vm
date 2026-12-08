(** * Translated aligned CLINT store success, virtual *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailScalarPhysicalBus
  PCBridge ClockBridge MemComposition ScalarAccessExecuteStore ScalarAccessVirtualWrite
  ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad ScalarAccessTrapHandler
  ScalarAccessOrdinaryTrapHandler ScalarAccessTranslateWrite.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.

Local Definition handle := sail_scalar_physical_effects board.
Theorem scalar_exact_board_clint_translated_aligned_store_success_run
    pre translated written mem_pre mem_post va pa w (source : word64) ai paged tpage ttrans tea twrite :
  let width := width_bytes_Z w in
  is_aligned va w = true ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, mem_pre) paged (pre, mem_pre) tpage ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem_pre) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem_post) ttrans ->
  sail_run handle
    (Sail.mem_write_ea (ST.Physaddr pa) width (ST.AccessInfo_eff_privilege ai)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
    (translated, mem_post) (Values.Ok tt) (translated, mem_post) tea ->
  sail_run handle
    (Sail.checked_mem_write (ST.Physaddr pa) width (scalar_store_payload w source)
      (ST.Store ST.Data) ST.PBMT_PMA (ST.AccessInfo_eff_privilege ai) tt false false false)
    (translated, mem_post) (Values.Ok true) (written, mem_post) twrite ->
  exists trace,
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width (scalar_store_payload w source) (ST.Store ST.Data) ai false false false)
      (pre, mem_pre) (Values.Ok true) (written, mem_post) trace.
Proof.
  intros width Halign Hpage Htrans Hea Hwrite.
  pose proof (sail_translate_and_write_scalar_ram handle va pa width (scalar_store_payload w source)
    ai ST.PBMT_PMA tt (pre, mem_pre) (translated, mem_post) (written, mem_post) ttrans tea twrite
    Htrans Hea Hwrite) as Hfragment.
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
    (pre, mem_pre) (written, mem_post) (ST.register_lookup sail_priv_reg pre) paged first second tpre tpage (ttrans ++ tea ++ twrite)
    Hpre ltac:(apply MemComposition.memory_trigger_before_disabled)
    eq_refl Hsplit Hsingle Hpage Hfragment) as (trace & Hvirtual & _).
  exists trace. exact Hvirtual.
Qed.

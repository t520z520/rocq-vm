(** * Translated high SIG byte-PMP faults report the exact denied virtual byte *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan ScalarAccessBoardExactPma
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaClintTranslatedStoreValueFaultFragment
  ScalarAccessBoardExactPmaTranslatedHighSigStoreSplitPmpPhysical ScalarAccessFaultAddress
  ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler ClockBridge PCBridge.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem sail_sig_translated_split_store_version_pmp_fault
    va count (data : mword (8 * Z.of_nat (S count))) ai cs priv sys fault pre translated ttrans tpage :
  let pa := scalar_board_sig_version_write_pa_focused in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let width := Z.of_nat (S count) in
  let eff := effective_priv cs priv AccStore in
  let target := scalar_fault_address va pa fault in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target in
  (count = 4%nat \/ count = 6%nat) ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccStore pa (S count) pma_mmio_attrs) = Some fault ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tpage ->
  exists trace,
    sail_run handle
      (Sail.translate_and_write_value (ST.Virtaddr va) width data
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros pa mem width eff target ctx Hcount Hdeny Hpriv Hgva Hid Hregions Hpmp Hlegal Htranslate Hpage.
  pose proof (sail_scalar_fault_address_paged handle ai va pa fault (translated, mem) tpage Hpage) as Haddr.
  destruct (sail_sig_version_split_store_pmp_fault count cs priv sys translated fault
    Hcount Hid Hregions Hpmp Hlegal Hdeny) as (tea & Hea).
  fold pa mem width eff in Hea. rewrite <- Hpriv in Hea.
  assert (Hctx : Sail.mem_exception_context (ST.E_SAMO_Access_Fault tt) target ai = ctx).
  { exact (scalar_fault_mem_context false false target ai Hgva). }
  assert (Htrap : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) target ai)
    (translated, mem) (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated))
    (translated, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, sail_priv_reg, sail_pc.
    rewrite Hctx. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap as (ttrap & Htrap).
  exists (ttrans ++ tea ++ tpage ++ ttrap).
  exact (sail_translate_and_write_scalar_announce_fault handle va pa fault width data ai
    ST.PBMT_PMA tt (ST.E_SAMO_Access_Fault tt) target _
    (pre, mem) (translated, mem) (translated, mem) (translated, mem) (translated, mem)
    ttrans tea tpage ttrap Htranslate Hea Haddr Htrap).
Qed.

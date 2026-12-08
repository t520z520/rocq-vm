(** * Translated three- and six-byte stores to SIG version return access faults *)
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
  ScalarAccessBoardExactPmaTranslatedHighSigStoreNonstandardPhysical ScalarAccessFaultAddress
  ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler ClockBridge PCBridge.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem sail_sig_translated_nonstandard_store_version_rejected
    va len (data : mword (8 * Z.of_nat len)) ai cs priv sys pre translated ttrans tpage :
  let pa := scalar_board_sig_version_write_pa_focused in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let width := Z.of_nat len in
  let eff := effective_priv cs priv AccStore in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  (len = 3%nat \/ len = 6%nat) ->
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
  intros pa mem width eff ctx Hlen Hpriv Hgva Hid Hregions Hpmp Hlegal Htranslate Hpage.
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa (translated, mem) tpage Hpage) as Haddr.
  assert (Hfaultaddr : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
  rewrite Hfaultaddr in Haddr.
  destruct (scalar_exact_board_sig_nonstandard_physical_store_fault len data cs eff sys translated
    Hlen Hregions Hpmp Hlegal Hid) as [(tea & Hea) | (tea & twrite & Hea & Hchecked)].
  - fold pa mem width eff in Hea. rewrite <- Hpriv in Hea.
    assert (Hctx : Sail.mem_exception_context (ST.E_SAMO_Access_Fault tt) va ai = ctx).
    { exact (scalar_fault_mem_context false false va ai Hgva). }
    assert (Htrap : exists ttrap, sail_run handle
      (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) va ai)
      (translated, mem) (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated))
      (translated, mem) ttrap).
    { unfold Sail.memory_exception, Sail.trap, sail_priv_reg, sail_pc.
      rewrite Hctx. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
    destruct Htrap as (ttrap & Htrap).
    exists (ttrans ++ tea ++ tpage ++ ttrap).
    exact (sail_translate_and_write_scalar_announce_fault handle va pa pa width data ai
      ST.PBMT_PMA tt (ST.E_SAMO_Access_Fault tt) va _
      (pre, mem) (translated, mem) (translated, mem) (translated, mem) (translated, mem)
      ttrans tea tpage ttrap Htranslate Hea Haddr Htrap).
  - fold pa mem width eff in Hea, Hchecked. rewrite <- Hpriv in Hea, Hchecked.
    assert (Hwrite : sail_run handle
        (Sail.mem_write_value (ST.Physaddr pa) width data
          (ST.AccessInfo_eff_privilege ai) (ST.Store ST.Data) ST.PBMT_PMA false false false)
        (translated, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt))
        (translated, mem) (twrite ++ [])).
    { unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
      eapply sail_run_bind with (tr1 := twrite) (tr2 := []); [exact Hchecked|constructor]. }
    exact (sail_clint_translated_store_value_fault_fragment board va pa pa va width
      data ai pre translated translated mem mem ttrans tea (twrite ++ []) tpage
      Hgva Htranslate Hea Hwrite Haddr).
Qed.

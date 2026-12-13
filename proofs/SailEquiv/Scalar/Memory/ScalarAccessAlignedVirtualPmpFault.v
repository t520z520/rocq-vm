(** * First PMP denial of a naturally aligned translated scalar access *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv PCBridge ClockBridge
  HartStateEquiv Sv39EquivPmpScan SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessSailPma ScalarAccessVirtualLoadPmpFault ScalarAccessVirtualStorePmpFault
  ScalarAccessAlignedVirtualLoad ScalarAccessAlignedRange ScalarAccessAlignedPmpDenial
  BoundaryOutcomeAgreement.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_fault_address_at_start va pa : scalar_fault_address va pa pa = va.
Proof. unfold scalar_fault_address. rewrite Z.sub_diag. apply bv_add_Z_0. Qed.

Theorem scalar_aligned_virtual_load_pmp_fault_agrees bcfg cfg translate cs priv tlb tlb'
    s s' rom ram (va : vaddr) (pa : paddr) (w : AccessWidth)
    ai attrs walk paging_trace translate_trace fault_paging_trace :
  let eff := effective_priv cs priv AccLoad in
  let width := width_bytes_Z w in
  let len := width_bytes w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let ctx := Sail.mem_exception_context (pmp_sail_fault AccLoad) va ai in
  is_aligned va w = true ->
  is_aligned pa w = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  translation_active cs eff = true ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) paging_trace ->
  translate cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) translate_trace ->
  pma_check_range cfg pa width AccLoad false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = false ->
  Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s') ->
  R_pmp cs s' ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  paddr_valid pa = true ->
  sail_physical_byte_range (Virt.vb_ram_base bcfg) (Virt.vb_ram_size bcfg) pa len = true ->
  bv_unsigned pa + width < bv_modulus 64 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s' = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s', mem) true (s', mem) fault_paging_trace ->
  exists trace,
    load_scalar_using translate cfg cs priv [] tlb va w walk
      (LoadFault ExcLoadAccessFault va tlb') /\
    sail_exception_outcome ctx = HTrap false (exception_code ExcLoadAccessFault) va /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s', ctx, sail_pc s')))
      (s', mem) trace.
Proof.
  intros eff width len mem handle ctx Hva Hpa Hpriv Hactive Hpaging Hsource Htranslate
    Hpma Hram Hdeny Hregions Hpmp Hlegal Hvalid Hrange Hnowrap Hhtif Hclint Hsig Hfaultpaging.
  pose proof (scalar_aligned_first_pmp_denied cs eff AccLoad pa w attrs Hpa Hdeny) as Hfault.
  assert (Hreads : scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa len attrs) [] (inr pa)).
  { unfold len. rewrite ScalarAccessAlignedRange.scalar_aligned_checks_are_single by exact Hpa.
    rewrite Hdeny. constructor. }
  destruct (scalar_virtual_load_pmp_fault_agrees bcfg cfg translate cs priv tlb tlb'
    s s' rom ram va pa pa w ai attrs walk [] paging_trace translate_trace fault_paging_trace
    Hpriv Hactive (scalar_virtual_ranges_aligned va w true Hva) Hpaging Hsource Htranslate
    Hpma Hram Hfault Hreads Hregions Hpmp Hlegal Hvalid Hrange Hnowrap Hhtif Hclint Hsig Hfaultpaging)
    as (tr & _ & Hlabel & Hrun).
  cbv zeta in Hlabel, Hrun. rewrite scalar_fault_address_at_start in Hlabel, Hrun.
  exists tr. split.
  - exact (scalar_aligned_load_pmp_denied_source translate cfg cs priv [] tlb tlb'
      va pa w walk Hva Hsource Hdeny).
  - split; assumption.
Qed.

Theorem scalar_aligned_virtual_store_pmp_fault_agrees bcfg cfg translate cs priv tlb tlb'
    s s' rom ram (va : vaddr) (pa : paddr) (w : AccessWidth)
    (value : mword (8 * width_bytes_Z w)) ai attrs walk paging_trace translate_trace fault_paging_trace :
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z w in
  let len := width_bytes w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let bytes := bv_to_little_endian width 8 (bv_unsigned value) in
  let ctx := Sail.mem_exception_context (pmp_sail_fault AccStore) va ai in
  is_aligned va w = true ->
  is_aligned pa w = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  translation_active cs eff = true ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) paging_trace ->
  translate cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) translate_trace ->
  pma_check_range cfg pa width AccStore false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  pmp_check (csr_pmp cs) eff pa w AccStore = false ->
  Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s') ->
  R_pmp cs s' ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  paddr_valid pa = true ->
  bv_unsigned pa + width < bv_modulus 64 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s' = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s', mem) true (s', mem) fault_paging_trace ->
  exists trace,
    store_scalar_using translate cfg cs priv [] tlb va w bytes walk
      (StoreFault ExcStoreAccessFault va [] tlb') /\
    sail_exception_outcome ctx = HTrap false (exception_code ExcStoreAccessFault) va /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width value (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s', ctx, sail_pc s')))
      (s', mem) trace.
Proof.
  intros eff width len mem handle bytes ctx Hva Hpa Hpriv Hactive Hpaging Hsource Htranslate
    Hpma Hram Hdeny Hregions Hpmp Hlegal Hvalid Hnowrap Hhtif Hclint Hsig Hfaultpaging.
  pose proof (scalar_aligned_first_pmp_denied cs eff AccStore pa w attrs Hpa Hdeny) as Hfault.
  destruct (scalar_virtual_store_pmp_fault_agrees bcfg cfg translate cs priv tlb tlb'
    s s' rom ram va pa pa w value ai attrs walk paging_trace translate_trace fault_paging_trace
    Hpriv Hactive (scalar_virtual_ranges_aligned va w true Hva) Hpaging Hsource Htranslate
    Hpma Hram Hfault Hregions Hpmp Hlegal Hvalid Hnowrap Hhtif Hclint Hsig Hfaultpaging)
    as (tr & _ & Hlabel & Hrun).
  cbv zeta in Hlabel, Hrun. rewrite scalar_fault_address_at_start in Hlabel, Hrun.
  exists tr. split.
  - exact (scalar_aligned_store_pmp_denied_source translate cfg cs priv [] tlb tlb'
      va pa w bytes walk Hva Hsource Hdeny).
  - split; assumption.
Qed.

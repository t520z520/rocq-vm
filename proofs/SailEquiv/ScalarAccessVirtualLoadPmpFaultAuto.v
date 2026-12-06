(** * Paired paged load PMP fault with automatically constructed source prefix *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv PCBridge
  ClockBridge HartStateEquiv Sv39EquivPmpScan SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessSailPma ScalarAccessPmpLoadRangeFault ScalarAccessFaultAddress
  ScalarAccessSourceGeometry ScalarAccessVirtualRead BoundaryOutcomeAgreement
  MemComposition RamChunks ScalarAccessVirtualLoadPmpFault
  ScalarAccessReadRangeFaultPartition.

Import ListNotations.
Open Scope Z_scope.

(** The source transaction prefix is obtained from the first denied source PMP
    check. It is then paired with Sail's virtual-load trap proof. *)
Theorem scalar_virtual_load_pmp_fault_agrees_auto
    bcfg cfg translate cs priv tlb tlb' s s' rom ram
    (va : vaddr) (pa fault : paddr) (w : AccessWidth)
    ai attrs walk paging_trace translate_trace fault_paging_trace :
  let eff := effective_priv cs priv AccLoad in
  let width := width_bytes_Z w in
  let len := width_bytes w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let target := scalar_fault_address va pa fault in
  let ctx := Sail.mem_exception_context (pmp_sail_fault AccLoad) target ai in
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len)] ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) paging_trace ->
  translate cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) translate_trace ->
  pma_check_range cfg pa width AccLoad false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len attrs) = Some fault ->
  Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s') ->
  R_pmp cs s' ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  paddr_valid pa = true ->
  sail_physical_byte_range (vb_ram_base bcfg) (vb_ram_size bcfg) pa len = true ->
  bv_unsigned pa + width < bv_modulus 64 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s' = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s', mem) true (s', mem) fault_paging_trace ->
  exists reads prefix_len trace,
    scalar_read_ranges translate cfg cs priv [] tlb [(va, len)] (walk ++ reads)
      (LoadFault ExcLoadAccessFault target tlb') /\
    bus_txns_step (ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg)) reads ram ram /\
    flat_map data_read_bytes reads =
      addressed_bytes pa (mem_read_bytes ram pa prefix_len) /\
    (prefix_len <= len)%nat /\
    sail_exception_outcome ctx = HTrap false (exception_code ExcLoadAccessFault) target /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s', ctx, sail_pc s')))
      (s', mem) trace.
Proof.
  intros eff width len mem handle target ctx Hpriv Hactive Hranges Hpaging
    Hsource Htranslate Hpma Hram Hfault Hregions Hpmp Hlegal Hvalid Hrange Hnowrap
    Hhtif Hclint Hsig Hfaultpaging.
  assert (Hlen : (1 <= len <= 8)%nat).
  { destruct w; cbv [len width_bytes]; lia. }
  pose proof Hrange as Hbounds.
  unfold sail_physical_byte_range in Hbounds.
  apply bool_decide_eq_true_1 in Hbounds as [Hlo Hhi].
  destruct (scalar_ram_read_range_first_pmp_denied_source_auto
    translate cfg cs priv tlb tlb' [] va pa len [] walk attrs fault
    (vb_ram_base bcfg) (vb_ram_size bcfg) ram
    Hsource Hpma Hlen Hram Hfault Hlo Hhi Hnowrap)
    as (reads & prefix_len & [Hreads [Hchunks [Hbus [Hbytes Hprefixlen]]]]).
  destruct (scalar_virtual_load_pmp_fault_agrees bcfg cfg translate cs priv tlb tlb'
    s s' rom ram va pa fault w ai attrs walk reads paging_trace translate_trace
    fault_paging_trace Hpriv Hactive Hranges Hpaging Hsource Htranslate Hpma Hram
    Hfault Hchunks Hregions Hpmp Hlegal Hvalid Hrange Hnowrap Hhtif Hclint Hsig
    Hfaultpaging) as (trace & _ & [Htrap Hrun]).
  exists reads, prefix_len, trace.
  repeat split; assumption.
Qed.

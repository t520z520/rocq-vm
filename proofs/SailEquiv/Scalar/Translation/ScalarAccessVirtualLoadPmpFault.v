(** * A paged scalar load reports its first PMP denial *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv PCBridge ClockBridge
  HartStateEquiv Sv39EquivPmpScan SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessSailPma ScalarAccessPmpLoadRangeFault ScalarAccessFaultAddress
  ScalarAccessSourceGeometry ScalarAccessVirtualRead BoundaryOutcomeAgreement MemComposition.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_virtual_load_pmp_fault_agrees bcfg cfg translate cs priv tlb tlb'
    s s' rom ram (va : vaddr) (pa fault : paddr) (w : AccessWidth)
    ai attrs walk reads paging_trace translate_trace fault_paging_trace :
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
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) translate_trace ->
  pma_check_range cfg pa width AccLoad false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len attrs) = Some fault ->
  scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa len attrs) reads (inr fault) ->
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
    scalar_read_ranges translate cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) (walk ++ reads)
      (LoadFault ExcLoadAccessFault target tlb') /\
    sail_exception_outcome ctx = HTrap false (exception_code ExcLoadAccessFault) target /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s', ctx, sail_pc s')))
      (s', mem) trace.
Proof.
  intros eff width len mem handle target ctx Hpriv Hactive Hranges Hpaging Hsource Htranslate
    Hpma Hram Hfault Hreads Hregions Hpmp Hlegal Hvalid Hrange Hnowrap Hhtif Hclint Hsig Hfaultpaging.
  assert (Hlen : (1 <= len <= 8)%nat) by (destruct w; cbv [len width_bytes]; lia).
  destruct (scalar_load_pmp_range_fault_agrees bcfg cfg translate cs priv tlb tlb' s' rom ram
    va pa fault len attrs walk reads Hlen Hsource Hpma Hram Hfault Hreads Hregions Hpmp Hlegal
    Hvalid Hrange Hnowrap Hhtif Hclint Hsig) as (read_trace & Hload & Hphysical).
  pose proof (sail_scalar_fault_address_paged handle ai va pa fault (s', mem)
    fault_paging_trace Hfaultpaging) as Haddress.
  assert (Htrap : exists trace, sail_run handle
    (Sail.memory_exception (pmp_sail_fault AccLoad) target ai) (s', mem)
    (ST.Trap (ST.register_lookup sail_priv_reg s', ctx, sail_pc s')) (s', mem) trace).
  { unfold Sail.memory_exception, Sail.trap. unfold ctx, sail_priv_reg, sail_pc.
    eexists. econstructor; [reflexivity |]. econstructor; [reflexivity | constructor]. }
  destruct Htrap as [trap_trace Htrap].
  cbv zeta in Hphysical. fold eff mem in Hphysical. rewrite <- Hpriv in Htranslate, Hphysical.
  pose proof (sail_translate_and_read_scalar_physical_fault handle va pa fault width ai
    ST.PBMT_PMA tt (pmp_sail_fault AccLoad) target _ (s, mem) (s', mem) (s', mem) (s', mem) (s', mem)
    translate_trace read_trace fault_paging_trace trap_trace Htranslate Hphysical Haddress Htrap)
    as Hread.
  destruct (sail_scalar_virtual_ranges_agree va true w) as (first & second & Hsplit & Hplan).
  assert (Hsingle : (true && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite Hranges in Hplan.
    destruct (true && (0 <? second))%bool; [discriminate Hplan | reflexivity]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists privilege_trace,
    sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) privilege_trace).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hpre as [privilege_trace Hpre].
  eexists. split; [now rewrite Hactive, Hranges | split; [reflexivity |]].
  eapply sail_vmem_read_addr_single_fragment_fault; try eassumption.
  - intros T e [regs ram']. reflexivity.
  - apply MemComposition.memory_trigger_before_disabled.
  - reflexivity.
Qed.

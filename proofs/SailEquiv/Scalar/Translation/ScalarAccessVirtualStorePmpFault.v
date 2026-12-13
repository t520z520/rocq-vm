(** * A paged scalar store reports the first PMP denial before writing RAM *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv PCBridge ClockBridge
  HartStateEquiv Sv39EquivPmpScan SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessSailPma ScalarAccessPmpRangeFault ScalarAccessFaultAddress
  ScalarAccessSourceGeometry ScalarAccessVirtualWrite BoundaryOutcomeAgreement MemComposition.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_virtual_store_pmp_fault_agrees bcfg cfg translate cs priv tlb tlb'
    s s' rom ram (va : vaddr) (pa fault : paddr) (w : AccessWidth)
    (value : mword (8 * width_bytes_Z w)) ai attrs walk paging_trace translate_trace fault_paging_trace :
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z w in
  let len := width_bytes w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let bytes := bv_to_little_endian width 8 (bv_unsigned value) in
  let target := scalar_fault_address va pa fault in
  let ctx := Sail.mem_exception_context (pmp_sail_fault AccStore) target ai in
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len)] ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) paging_trace ->
  translate cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) translate_trace ->
  pma_check_range cfg pa width AccStore false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len attrs) = Some fault ->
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
    scalar_write_ranges translate cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) bytes walk
      (StoreFault ExcStoreAccessFault target [] tlb') /\
    sail_exception_outcome ctx = HTrap false (exception_code ExcStoreAccessFault) target /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width value (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s', ctx, sail_pc s')))
      (s', mem) trace.
Proof.
  intros eff width len mem handle bytes target ctx Hpriv Hactive Hranges Hpaging Hsource Htranslate
    Hpma Hram Hfault Hregions Hpmp Hlegal Hvalid Hnowrap Hhtif Hclint Hsig Hfaultpaging.
  assert (Hlen : (1 <= len <= 8)%nat) by (destruct w; cbv [len width_bytes]; lia).
  destruct (scalar_store_pmp_range_fault_agrees bcfg cfg translate cs priv tlb tlb' s' rom ram
    va pa fault len attrs bytes walk Hlen Hsource Hpma Hram Hfault Hregions Hpmp Hlegal
    Hvalid Hnowrap Hhtif Hclint Hsig) as (announce_trace & Hstore & Hannounce).
  pose proof (sail_scalar_fault_address_paged handle ai va pa fault (s', mem)
    fault_paging_trace Hfaultpaging) as Haddress.
  assert (Htrap : exists trace, sail_run handle
    (Sail.memory_exception (pmp_sail_fault AccStore) target ai) (s', mem)
    (ST.Trap (ST.register_lookup sail_priv_reg s', ctx, sail_pc s')) (s', mem) trace).
  { unfold Sail.memory_exception, Sail.trap. unfold ctx, sail_priv_reg, sail_pc.
    eexists. econstructor; [reflexivity |]. econstructor; [reflexivity | constructor]. }
  destruct Htrap as [trap_trace Htrap].
  cbv zeta in Hannounce. fold eff mem in Hannounce. rewrite <- Hpriv in Htranslate, Hannounce.
  pose proof (sail_translate_and_write_scalar_announce_fault handle va pa fault width value ai
    ST.PBMT_PMA tt (pmp_sail_fault AccStore) target _ (s, mem) (s', mem) (s', mem) (s', mem) (s', mem)
    translate_trace announce_trace fault_paging_trace trap_trace Htranslate Hannounce Haddress Htrap)
    as Hwrite.
  destruct (sail_scalar_virtual_ranges_agree va true w) as (first & second & Hsplit & Hplan).
  assert (Hsingle : (true && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite Hranges in Hplan.
    destruct (true && (0 <? second))%bool; [discriminate Hplan | reflexivity]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hread : exists privilege_trace,
    sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) privilege_trace).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hread as [privilege_trace Hread].
  destruct (sail_vmem_write_addr_single_fragment handle
    ltac:(intros; destruct st; reflexivity) (ST.Virtaddr va) w ai value
    (s, mem) (s', mem) current true first second privilege_trace paging_trace
    (translate_trace ++ announce_trace ++ fault_paging_trace ++ trap_trace)
    Hread ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl
    Hsplit Hsingle Hpaging Hwrite) as (trace & Hvirtual & Htrace).
  exists trace. split; [now rewrite Hactive, Hranges | split; [reflexivity | exact Hvirtual]].
Qed.

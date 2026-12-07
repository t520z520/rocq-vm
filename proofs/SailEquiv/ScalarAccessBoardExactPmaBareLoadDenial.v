(** * Bare singleton LOAD physical faults at the original or denied chunk address *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  HartStateEquiv ClockBridge PCBridge SailPhysicalBus SailScalarPhysicalBus
  Sv39EquivPmpScan MemComposition RamChunks ScalarAccessPaging ScalarAccessBareTranslation
  ScalarAccessFaultAddress ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler
  ScalarAccessSourceGeometry ScalarAccessMisalignedRam ScalarAccessVirtualRead
  ScalarAccessSailPma ScalarAccessVirtualPmaDenial ScalarAccessSourceRamTrace
  ScalarAccessReadRangeFaultSuccessTrace ScalarAccessPmpLoadRangeFault
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamRange
  ScalarAccessBoardExactPmaLoadFragmentDenial.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_bare_load_chunk_fault_address va fault :
  scalar_fault_address va va fault = fault.
Proof.
  unfold scalar_fault_address. apply bv_eq. rewrite bv_add_Z_unsigned.
  replace (bv_unsigned va + (bv_unsigned fault - bv_unsigned va))
    with (bv_unsigned fault) by lia.
  apply bv_wrap_small, bv_unsigned_in_range.
Qed.

(** The configured Bare exception path uses the entire physical fault
    address. The same address is returned for valid and invalid PA ranges. *)
Lemma sail_bare_load_fragment_fault_address board s mem ai va fault tpaging :
  let handle := sail_scalar_physical_effects board in
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) false (s, mem) tpaging ->
  exists trace, sail_run handle
    (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr va) (ST.Physaddr fault))
    (s, mem) fault (s, mem) trace.
Proof.
  intros handle Hpaging. unfold Sail.exception_vaddr.
  assert (Hslice : @subrange_vec_dec 64 fault (Sail.xlen - 1) 0 = fault).
  { change (Sail.xlen - 1) with (8 * 1 * width_bytes_Z W8 - 1).
    pose proof (MemComposition.sail_subrange_full_width W8 fault) as Hfull.
    now rewrite autocast_refl in Hfull. }
  eexists. eapply sail_run_bind; [exact Hpaging|].
  cbn beta iota zeta.
  set (r := ST.R_list_PMA_Region ST.pma_regions).
  eapply sail_run_bind with (v := ST.register_lookup r s) (s1 := (s, mem)).
  - econstructor; [reflexivity|constructor].
  - cbn beta iota zeta. rewrite Hslice. unfold Sail.plat_invalid_physical_address.
    destruct (Sail.is_valid_physaddr _ _); constructor.
Qed.

(** The operand supplied to virtual memory has already had its pointer
    transformation. Here the access info has zero masking length and ordinary
    non-guest privilege. Bare translation keeps both the address and state. *)
Theorem scalar_exact_board_bare_single_fragment_load_physical_fault
    ram_size cs priv tlb s rom ram va fault w reads tread :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let eff := effective_priv cs priv AccLoad in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let width := width_bytes_Z w in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) fault in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s) in
  is_aligned va w = false ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, width_bytes w)]
    reads (LoadFault ExcLoadAccessFault fault tlb) ->
  sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
    (ST.Physaddr va) width false false false)
    (s, mem) (Values.Err (ST.Physaddr fault, ST.E_Load_Access_Fault tt)) (s, mem) tread ->
  exists trace,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w reads
      (LoadFault ExcLoadAccessFault fault tlb) /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (s, mem) trace.
Proof.
  intros board cfg mem handle eff ai width ctx outcome Hmisaligned Hprofile Hbare Hsource Hread.
  destruct (sail_scalar_translate_bare board cs eff va (ST.Load ST.Data) s mem
    Hprofile Hbare eq_refl) as [ttrans Htrans].
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as [tpage Hpage].
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) (translation_active cs eff) (s, mem) tpage) in Hpage.
  rewrite Hbare in Hpage.
  destruct (sail_bare_load_fragment_fault_address board s mem ai va fault tpage Hpage)
    as [taddr Haddr].
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  assert (Hcontext : Sail.mem_exception_context (ST.E_Load_Access_Fault tt) fault ai = ctx).
  { exact (scalar_fault_mem_context true false fault ai Hgva). }
  assert (Herror : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_Load_Access_Fault tt) fault ai)
    (s, mem) outcome (s, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, outcome, sail_priv_reg, sail_pc.
    rewrite Hcontext. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Herror as [ttrap Htrap].
  pose proof (sail_translate_and_read_scalar_physical_fault handle va va fault width ai ST.PBMT_PMA tt
    (ST.E_Load_Access_Fault tt) fault outcome (s, mem) (s, mem) (s, mem) (s, mem) (s, mem)
    ttrans tread taddr ttrap Htrans Hread Haddr Htrap) as Hfragment.
  destruct (sail_scalar_virtual_ranges_agree va false w) as (first & second & Hsplit & _).
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as [pre Hpre].
  exists (pre ++ tpage ++ (ttrans ++ tread ++ taddr ++ ttrap)). split.
  - apply (proj2 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
      tlb va w reads (LoadFault ExcLoadAccessFault fault tlb) eq_refl Hmisaligned)).
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) reads
      (LoadFault ExcLoadAccessFault fault tlb)).
    rewrite Hbare. exact Hsource.
  - exact (sail_vmem_read_addr_single_fragment_fault handle
      ltac:(intros T e [regs memory]; reflexivity) (ST.Virtaddr va) w ai
      (s, mem) (s, mem) current false first second outcome pre tpage
      (ttrans ++ tread ++ taddr ++ ttrap) Hpre
      ltac:(apply MemComposition.memory_trigger_before_disabled)
      eq_refl Hsplit eq_refl Hpage Hfragment).
Qed.

Theorem scalar_exact_board_bare_single_fragment_load_pma_denied ram_size cs priv tlb s rom ram va w :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let eff := effective_priv cs priv AccLoad in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let width := width_bytes_Z w in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) va in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s) in
  0 < ram_size <= 0x80000000 ->
  is_aligned va w = false ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions ram_size ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pma_check_range cfg va width AccLoad false false = None ->
  exists trace,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w []
      (LoadFault ExcLoadAccessFault va tlb) /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (s, mem) trace.
Proof.
  intros board cfg mem handle eff ai width ctx outcome Hsize Hmisalign Hprofile Hbare Htable
    Hpmp Hlegal Hpma.
  assert (Hwidth : 0 < width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  destruct (sail_exact_board_load_fragment_pma_denied ram_size rom ram cs s eff va width
    Hsize Hwidth Htable Hpma Hpmp Hlegal) as [tcheck Hchecked].
  destruct (ScalarAccessVirtualPmaDenial.scalar_mem_read_fault_from_checked
    handle (pmp_sail_priv eff) va width (s, mem) (s, mem) tcheck Hchecked)
    as [tread Hread].
  assert (Htranslate : translate_addr_direct cfg cs tlb priv AccLoad va [] (TransOk va tlb)).
  { now apply TransDirect_Bare. }
  assert (Hsource : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    [(va, width_bytes w)] [] (LoadFault ExcLoadAccessFault va tlb)).
  { eapply ScalarReadRangesPmaFault; eassumption. }
  exact (scalar_exact_board_bare_single_fragment_load_physical_fault
    ram_size cs priv tlb s rom ram va va w [] tread Hmisalign Hprofile Hbare Hsource Hread).
Qed.

Theorem scalar_exact_board_bare_single_fragment_load_pmp_denied ram_size cs priv tlb s rom ram va fault w :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccLoad in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let len := width_bytes w in
  let width := width_bytes_Z w in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) fault in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s) in
  0 < ram_size <= 0x80000000 ->
  is_aligned va w = false ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) va len = true ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad va len pma_ram_attrs) = Some fault ->
  exists reads prefix_len trace,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w reads
      (LoadFault ExcLoadAccessFault fault tlb) /\
    bus_txns_step bus reads ram ram /\
    Forall scalar_ram_load_store_success reads /\
    flat_map data_read_bytes reads = addressed_bytes va (mem_read_bytes ram va prefix_len) /\
    (prefix_len <= len)%nat /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (s, mem) trace.
Proof.
  intros board cfg mem handle bus eff ai len width ctx outcome Hsize Hmisalign Hprofile Hbare Htable
    Hhtif Hpmp Hlegal Hrange Hdeny.
  assert (Hlen : (1 <= len <= 8)%nat) by (destruct w; cbv [len width_bytes]; lia).
  destruct (scalar_exact_board_ram_range_permissions ram_size s va len false Hsize Hlen Hrange Htable)
    as (Hpma & _ & Hnowrap & Hclint & Hsig).
  assert (Hregions : Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)).
  { rewrite Htable. exact (proj1 (scalar_exact_board_pma_tables_agree ram_size Hsize)). }
  pose proof Hrange as Hbounds.
  unfold sail_physical_byte_range in Hbounds.
  apply bool_decide_eq_true_1 in Hbounds as [Hlo Hhi].
  assert (Hvalid : paddr_valid va = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned va < 72057594037927936).
    change (bv_unsigned va + Z.of_nat len <= 0x80000000 + ram_size) in Hhi.
    lia. }
  assert (Htranslate : translate_addr_direct cfg cs tlb priv AccLoad va [] (TransOk va tlb)).
  { now apply TransDirect_Bare. }
  destruct (scalar_ram_read_first_denied_prefix_success cs eff [] va len pma_ram_attrs fault
      (vb_ram_base board) (vb_ram_size board) ram Hlen eq_refl Hdeny Hlo Hhi Hnowrap)
    as (reads & prefix_len & Hchunks & Hserved & Hsuccess & Hbytes & Hprefix).
  destruct (scalar_load_pmp_range_fault_agrees board cfg translate_addr_direct
    cs priv tlb tlb s rom ram va va fault len pma_ram_attrs [] reads
    Hlen Htranslate Hpma eq_refl Hdeny Hchunks Hregions Hpmp Hlegal Hvalid Hrange Hnowrap Hhtif Hclint Hsig)
    as (tread & Hsource & Hread).
  rewrite scalar_bare_load_chunk_fault_address in Hsource.
  destruct (scalar_exact_board_bare_single_fragment_load_physical_fault
    ram_size cs priv tlb s rom ram va fault w reads tread Hmisalign Hprofile Hbare Hsource Hread)
    as (trace & Hload & Hrun).
  exists reads, prefix_len, trace.
  exact (conj Hload (conj Hserved (conj Hsuccess (conj Hbytes (conj Hprefix Hrun))))).
Qed.

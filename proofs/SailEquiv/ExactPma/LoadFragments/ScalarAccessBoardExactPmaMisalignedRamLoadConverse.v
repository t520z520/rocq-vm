(** * Reflect an actual generated singleton RAM LOAD into source ranges *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv ScalarAccessPaging PmpEquiv
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan Sv39EquivWalkBody
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaRam ScalarAccessBoardExactPmaMisalignedRamLoad
  ScalarAccessMisalignedRam ScalarAccessReadRangeSuccessTrace ScalarAccessSourceRamTrace.

From RocqVMProofs.SailEquiv Require Import ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessBoardExactPma ScalarAccessReadRam.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

(** Reflect the actual generated translation, then use the exact PMA RAM
    theorem to reconstruct a successful direct source range. The actual
    `vmem_read_addr` run is compared with the canonical generated run built
    by the forward data theorem, fixing its result and full trace. *)
Theorem scalar_exact_board_single_fragment_misaligned_ram_load_converse
    h s translated rom ram (va : vaddr) (pa : paddr) w ai trace paging_trace translate_trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let paged := translation_active cs eff in
  let mem := mkSailPhysicalMemory rom ram in
  let len := width_bytes w in
  0 < 0x80000000 <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = false ->
  scalar_virtual_ranges paged va w = [(va, len)] ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt))
    (translated, mem) translate_trace ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) paged (s, mem) paging_trace ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  R_pmp cs translated ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board)
    pa len = true ->
  sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (scalar_ram_read_payload ram pa len))
    (translated, mem) trace ->
  exists tlb' walk reads canonical_trace,
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') /\
    bus_txns_step bus walk ram ram /\
    load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w (walk ++ reads)
      (LoadOk (mem_read_bytes ram pa len) tlb') /\
    bus_txns_step bus (walk ++ reads) ram ram /\
    Forall scalar_ram_load_store_success (walk ++ reads) /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok (scalar_ram_read_payload ram pa len)) (translated, mem) canonical_trace /\
    trace = canonical_trace.
Proof.
  intros cs priv eff paged mem len Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal
    Hmisaligned Hranges Hinfo Htranslate Hpaging_run Htable Hhtif Hpmp Hallowed Hrange Hactual.
  destruct (scalar_exact_board_translation_reflects 0x80000000 0 h s rom ram AccLoad va
    (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) translate_trace
    Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Sv39PermLoad Htranslate)
    as (walk & result & Hsource & Hwalk_bus & Hptw & Hresult).
  destruct result as [reflected_pa tlb'|exc]; cbn beta iota zeta in Hresult.
  - destruct Hresult as (Hout & Hmem & _ & _ & _).
    inversion Hout; subst reflected_pa.
    destruct (scalar_exact_board_ram_data_permissions 0x80000000 translated pa w false
      Hsize Hrange Htable) as (Hpma & _ & Hnowrap & Hclint & Hsig).
    destruct (scalar_exact_board_single_fragment_misaligned_ram_load
      0x80000000 cs priv (hart_tlb h) tlb' s translated rom ram va pa w ai walk
      paging_trace translate_trace
      Hsize Hmisaligned Hranges Hinfo Hpaging_run Hsource Hwalk_bus Htranslate
      Htable Hhtif Hpmp Hlegal Hallowed Hrange)
      as (reads & canonical_trace & _ & Hload & Hdata_bus & Hcanonical).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcanonical Hactual)
      as (_ & _ & Htrace).
    assert (Hpolicy : cfg_sail_scalar_access cfg = true).
    { unfold cfg, board. reflexivity. }
    pose proof (proj1 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
      (hart_tlb h) va w (walk ++ reads) (LoadOk (mem_read_bytes ram pa len) tlb')
      Hpolicy Hmisaligned) Hload) as Hread_ranges.
    change (scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)]) in Hranges.
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
      (scalar_virtual_ranges (translation_active cs eff) va w) (walk ++ reads)
      (LoadOk (mem_read_bytes ram pa len) tlb')) in Hread_ranges.
    rewrite Hranges in Hread_ranges.
    pose proof (scalar_direct_read_ranges_success_trace cfg cs priv [] (hart_tlb h)
      [(va, len)] (walk ++ reads) (mem_read_bytes ram pa len) tlb' Hread_ranges) as Hsuccess.
    exists tlb', walk, reads, canonical_trace.
    repeat split; try assumption; try reflexivity.
    symmetry. exact Htrace.
  - destruct Hresult as (context & fault & Hout & _ & _ & _ & _ & _ & _ & _).
    discriminate.
Qed.

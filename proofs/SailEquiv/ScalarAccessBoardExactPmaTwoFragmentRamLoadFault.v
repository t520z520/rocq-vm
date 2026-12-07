(** * A high translation fault after an exact-board low RAM fragment *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement HartStateEquiv
  PmpEquiv Sv39EquivPmpScan ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad
  ScalarAccessMisalignedRam ScalarAccessTranslatedRamRead ScalarAccessVirtualRamReadSplitFault
  ScalarAccessOrdinaryTrapHandler ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamRange
  ScalarAccessBoardExactPmaTwoFragmentRamLoad ScalarAccessSourceRamTrace
  ScalarAccessReadRangeSuccessTrace ScalarAccessBoardSourceTranslationFault.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_two_fragment_load_high_translation_fault
    ram_size cs priv tlb mid_tlb s mid rom ram va pa_low w first ai exc exception
    walk_low walk_high paging_trace translate_low translate_high :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccLoad in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let ctx := scalar_address_exception_context exception va_high in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg mid, ctx, sail_pc mid) in
  0 < ram_size <= 0x80000000 ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) paging_trace ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) ->
  bus_txns_step bus walk_low ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa_low, ST.PBMT_PMA, tt)) (mid, mem) translate_low ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) mid =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) mid = None ->
  R_pmp cs mid ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_low len_low pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len_low = true ->
  translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransFault exc) ->
  bus_txns_step bus walk_high ram ram ->
  scalar_address_exception exc exception ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va_high) (ST.Load ST.Data) (pmp_sail_priv eff))
    (mid, mem) (Values.Err (ctx, tt)) (mid, mem) translate_high ->
  exists reads_low trace,
    let txns := (walk_low ++ reads_low) ++ walk_high in
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) txns
      (LoadFault exc va_high mid_tlb) /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w txns
      (LoadFault exc va_high mid_tlb) /\
    bus_txns_step bus txns ram ram /\
    Forall scalar_ram_load_store_success txns /\
    sail_exception_outcome ctx = HTrap false (exception_code exc) va_high /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (mid, mem) trace.
Proof.
  intros board cfg handle mem bus eff width second va_high len_low ctx outcome Hsize Hfirst Hsplit
    Hactive Hpriv Hpaging Hsrc_low Hwalk_low Htranslate_low Htable Hhtif Hpmp Hlegal Hallow Hrange
    Hsrc_high Hwalk_high Hkind Htranslate_high.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hlen_Z : Z.of_nat len_low = first).
  { unfold len_low. apply Z2Nat.id. lia. }
  assert (Hlen : (1 <= len_low <= 8)%nat).
  { split; apply Nat2Z.inj_le; rewrite Hlen_Z; lia. }
  destruct (scalar_exact_board_ram_range_permissions ram_size mid pa_low len_low false
    Hsize Hlen Hrange Htable) as (Hpma & Hsail_pma & Hnowrap & Hclint & Hsig).
  destruct (scalar_translated_ram_range_agrees board cfg translate_addr_direct cs priv tlb mid_tlb
    s mid rom ram va pa_low len_low ai pma_ram_attrs walk_low translate_low Hlen Hpriv Hsrc_low
    Htranslate_low Hsail_pma Hpma eq_refl Hpmp Hlegal Hallow Hrange Hnowrap Hhtif Hclint Hsig)
    as (reads_low & trail_low & Hsource_reads_low & Hreads_low & Hread_low).
  set (low := Z_to_bv (Z.to_N (8 * first))
    (little_endian_to_bv 8 (mem_read_bytes ram pa_low len_low))).
  pose proof
    (ScalarAccessBoardExactPmaTwoFragmentRamLoad.scalar_ram_read_fragment_at_width
      board (s, mem) (mid, mem) ram va pa_low ai len_low first _ Hlen_Z Hread_low)
    as Hread_low_width.
  assert (Hmisaligned : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hplan).
    fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
    assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
    rewrite (scalar_virtual_ranges_aligned va w true Halign), Hsecond in Hplan.
    discriminate Hplan. }
  assert (Hlabel : sail_exception_outcome ctx = HTrap false (exception_code exc) va_high).
  { exact (scalar_address_exception_outcome exc exception va_high Hkind). }
  rewrite <- Hpriv in Htranslate_high.
  destruct (scalar_virtual_ram_load_high_translation_fault_agrees board cfg translate_addr_direct
    cs priv tlb mid_tlb s mid mid rom ram va pa_low w first ai low exc ctx
    walk_low reads_low walk_high paging_trace (translate_low ++ trail_low) translate_high
    eq_refl Hmisaligned Hfirst Hsplit Hactive Hpaging Hsource_reads_low Hwalk_low Hreads_low
    Hread_low_width Hsrc_high Hwalk_high Htranslate_high Hlabel)
    as (pre & high_trap & Hsource & _ & Hbus & _ & Hsail).
  exists reads_low, (pre ++ paging_trace ++ (translate_low ++ trail_low) ++ translate_high ++ high_trap).
  cbn beta zeta. split.
  - apply (proj1 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
      tlb va w ((walk_low ++ reads_low) ++ walk_high) (LoadFault exc va_high mid_tlb)
      eq_refl Hmisaligned)). exact Hsource.
  - split; [exact Hsource|]. split; [exact Hbus|]. split.
    + apply Forall_app. split.
      * eapply scalar_direct_read_ranges_success_trace. exact Hsource_reads_low.
      * exact (scalar_sail_board_fault_translation_trace_success ram_size 0 cs mid_tlb priv
          AccLoad va_high walk_high exc ram Hsize Hsrc_high Hwalk_high).
    + exact (conj Hlabel Hsail).
Qed.

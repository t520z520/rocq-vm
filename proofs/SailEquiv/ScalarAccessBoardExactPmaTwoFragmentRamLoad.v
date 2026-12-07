(** * A paired cross-page scalar RAM load under the exact runtime PMA table *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus RamChunks HartStateEquiv PmpEquiv Sv39EquivPmpScan ScalarAccessReadRam
  ScalarAccessTranslatedRamRead ScalarAccessVirtualRamReadSplit ScalarAccessSourceGeometry
  ScalarAccessAlignedVirtualLoad ScalarAccessMisalignedRam
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamRange
  ScalarAccessSourceRamTrace ScalarAccessReadRangeSuccessTrace.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_ram_read_fragment_at_width board state final ram va pa ai len width trace :
  Z.of_nat len = width ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.translate_and_read_value (ST.Virtaddr va) (Z.of_nat len)
      (ST.Load ST.Data) ai false false false)
    state (Values.Ok (ST.Physaddr pa, scalar_ram_read_payload ram pa len)) final trace ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.translate_and_read_value (ST.Virtaddr va) width
      (ST.Load ST.Data) ai false false false)
    state (Values.Ok (ST.Physaddr pa,
      Z_to_bv (Z.to_N (8 * width)) (little_endian_to_bv 8 (mem_read_bytes ram pa len))))
    final trace.
Proof. intros <- Hrun. exact Hrun. Qed.

Local Lemma scalar_ram_read_fragment_payload_unsigned ram pa len width :
  Z.of_nat len = width ->
  bv_unsigned (Z_to_bv (Z.to_N (8 * width))
    (little_endian_to_bv 8 (mem_read_bytes ram pa len))) =
  little_endian_to_bv 8 (mem_read_bytes ram pa len).
Proof.
  intro Hwidth. apply Z_to_bv_small.
  pose proof (little_endian_to_bv_bound 8 (mem_read_bytes ram pa len)) as Hbound.
  rewrite length_mem_read_bytes in Hbound.
  unfold bv_modulus. rewrite Z2N.id by lia.
  replace (8 * width) with (Z.of_nat len * Z.of_N 8) by lia.
  exact Hbound.
Qed.

Theorem scalar_exact_board_two_fragment_misaligned_ram_load
    ram_size cs priv tlb mid_tlb final_tlb s mid final rom ram va pa_low pa_high w first ai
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
  let len_high := Z.to_nat second in
  let bytes := mem_read_bytes ram pa_low len_low ++ mem_read_bytes ram pa_high len_high in
  0 < ram_size <= 0x80000000 ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) paging_trace ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) ->
  translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransOk pa_high final_tlb) ->
  bus_txns_step bus walk_low ram ram ->
  bus_txns_step bus walk_high ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa_low, ST.PBMT_PMA, tt)) (mid, mem) translate_low ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va_high) (ST.Load ST.Data) (pmp_sail_priv eff))
    (mid, mem) (Values.Ok (ST.Physaddr pa_high, ST.PBMT_PMA, tt)) (final, mem) translate_high ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) mid =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) final =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) mid = None ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) final = None ->
  R_pmp cs mid ->
  R_pmp cs final ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_low len_low pma_ram_attrs) = None ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_high len_high pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len_low = true ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high len_high = true ->
  exists reads_low reads_high trace,
    let txns := (walk_low ++ reads_low) ++ (walk_high ++ reads_high) in
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) txns (LoadOk bytes final_tlb) /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w txns
      (LoadOk bytes final_tlb) /\
    bus_txns_step bus txns ram ram /\
    Forall scalar_ram_load_store_success txns /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok (Z_to_bv _ (little_endian_to_bv 8 bytes))) (final, mem) trace.
Proof.
  intros board cfg handle mem bus eff width second va_high len_low len_high bytes Hsize Hfirst Hsplit
    Hactive Hpriv Hpaging Hsource_low Hsource_high Hwalk_low Hwalk_high Htranslate_low Htranslate_high
    Htable_low Htable_high Hhtif_low Hhtif_high Hpmp_low Hpmp_high Hlegal Hallow_low Hallow_high
    Hrange_low Hrange_high.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hlen_low_Z : Z.of_nat len_low = first).
  { unfold len_low. apply Z2Nat.id. lia. }
  assert (Hlen_high_Z : Z.of_nat len_high = second).
  { unfold len_high. apply Z2Nat.id. unfold second. lia. }
  assert (Hlen_low : (1 <= len_low <= 8)%nat).
  { split; apply Nat2Z.inj_le; rewrite Hlen_low_Z; lia. }
  assert (Hlen_high : (1 <= len_high <= 8)%nat).
  { split; apply Nat2Z.inj_le; rewrite Hlen_high_Z; unfold second; lia. }
  destruct (scalar_exact_board_ram_range_permissions ram_size mid pa_low len_low false
    Hsize Hlen_low Hrange_low Htable_low)
    as (Hpma_low & Hsail_pma_low & Hnowrap_low & Hclint_low & Hsig_low).
  destruct (scalar_exact_board_ram_range_permissions ram_size final pa_high len_high false
    Hsize Hlen_high Hrange_high Htable_high)
    as (Hpma_high & Hsail_pma_high & Hnowrap_high & Hclint_high & Hsig_high).
  destruct (scalar_translated_ram_range_agrees board cfg translate_addr_direct cs priv tlb mid_tlb
    s mid rom ram va pa_low len_low ai pma_ram_attrs walk_low translate_low Hlen_low Hpriv
    Hsource_low Htranslate_low Hsail_pma_low Hpma_low eq_refl Hpmp_low Hlegal Hallow_low
    Hrange_low Hnowrap_low Hhtif_low Hclint_low Hsig_low)
    as (reads_low & trail_low & Hsource_reads_low & Hreads_low & Hread_low).
  destruct (scalar_translated_ram_range_agrees board cfg translate_addr_direct cs priv mid_tlb final_tlb
    mid final rom ram va_high pa_high len_high ai pma_ram_attrs walk_high translate_high Hlen_high Hpriv
    Hsource_high Htranslate_high Hsail_pma_high Hpma_high eq_refl Hpmp_high Hlegal Hallow_high
    Hrange_high Hnowrap_high Hhtif_high Hclint_high Hsig_high)
    as (reads_high & trail_high & Hsource_reads_high & Hreads_high & Hread_high).
  set (low := Z_to_bv (Z.to_N (8 * first))
    (little_endian_to_bv 8 (mem_read_bytes ram pa_low len_low))).
  set (high := Z_to_bv (Z.to_N (8 * second))
    (little_endian_to_bv 8 (mem_read_bytes ram pa_high len_high))).
  pose proof (scalar_ram_read_fragment_at_width board (s, mem) (mid, mem) ram va pa_low ai
    len_low first _ Hlen_low_Z Hread_low) as Hread_low_width.
  pose proof (scalar_ram_read_fragment_at_width board (mid, mem) (final, mem) ram va_high pa_high ai
    len_high second _ Hlen_high_Z Hread_high) as Hread_high_width.
  pose proof (scalar_ram_read_fragment_payload_unsigned ram pa_low len_low first Hlen_low_Z) as Hlow.
  pose proof (scalar_ram_read_fragment_payload_unsigned ram pa_high len_high second Hlen_high_Z) as Hhigh.
  destruct (scalar_virtual_ram_load_two_ranges_agree board cfg translate_addr_direct cs priv
    tlb mid_tlb final_tlb s mid final rom ram va pa_low pa_high w first ai low high
    paging_trace (translate_low ++ trail_low) (translate_high ++ trail_high)
    (walk_low ++ reads_low) (walk_high ++ reads_high) reads_low reads_high
    Hfirst Hsplit Hactive Hpaging Hsource_reads_low Hsource_reads_high Hreads_low Hreads_high
    Hread_low_width Hread_high_width Hlow Hhigh)
    as (pre & post & Hsource & _ & Hsail).
  assert (Hmisaligned : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hplan).
    fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
    assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
    rewrite (scalar_virtual_ranges_aligned va w true Halign), Hsecond in Hplan.
    discriminate Hplan. }
  exists reads_low, reads_high, (pre ++ paging_trace ++
    (translate_low ++ trail_low) ++ (translate_high ++ trail_high) ++ post).
  cbn beta zeta. split; [exact Hsource|]. split.
  - apply (proj2 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
      tlb va w ((walk_low ++ reads_low) ++ (walk_high ++ reads_high))
      (LoadOk bytes final_tlb) eq_refl Hmisaligned)). exact Hsource.
  - split.
    + eapply bus_txns_step_append with (s1 := ram); eapply bus_txns_step_append; eassumption.
    + split; [eapply scalar_direct_read_ranges_success_trace; exact Hsource|exact Hsail].
Qed.

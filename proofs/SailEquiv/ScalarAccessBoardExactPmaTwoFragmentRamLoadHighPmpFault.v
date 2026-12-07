(** * A high PMP fault after an exact-board low RAM fragment *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement HartStateEquiv
  PmpEquiv Sv39EquivPmpScan MemComposition RamChunks ScalarAccessSourceGeometry
  ScalarAccessAlignedVirtualLoad ScalarAccessMisalignedRam ScalarAccessTranslatedRamRead
  ScalarAccessVirtualRamReadSplit ScalarAccessVirtualReadSplitFault
  ScalarAccessOrdinaryTrapHandler ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamRange
  ScalarAccessBoardExactPmaTwoFragmentRamLoad ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmpFault
  ScalarAccessSourceRamTrace ScalarAccessReadRangeSuccessTrace.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_two_fragment_load_high_pmp_denied
    ram_size cs priv tlb mid_tlb final_tlb s mid translated rom ram va pa_low pa_high fault w first ai
    walk_low walk_high paging_trace translate_low translate_high fault_paging :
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
  let target := scalar_fault_address va_high pa_high fault in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) target in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) in
  0 < ram_size <= 0x80000000 ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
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
  translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransOk pa_high final_tlb) ->
  bus_txns_step bus walk_high ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va_high) (ST.Load ST.Data) (pmp_sail_priv eff))
    (mid, mem) (Values.Ok (ST.Physaddr pa_high, ST.PBMT_PMA, tt)) (translated, mem) translate_high ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  R_pmp cs translated ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high len_high = true ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccLoad pa_high len_high pma_ram_attrs) = Some fault ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) fault_paging ->
  exists reads_low reads_high prefix_len trace,
    let txns := (walk_low ++ reads_low) ++ (walk_high ++ reads_high) in
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) txns
      (LoadFault ExcLoadAccessFault target final_tlb) /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w txns
      (LoadFault ExcLoadAccessFault target final_tlb) /\
    bus_txns_step bus txns ram ram /\
    Forall scalar_ram_load_store_success txns /\
    flat_map data_read_bytes reads_high = addressed_bytes pa_high (mem_read_bytes ram pa_high prefix_len) /\
    (prefix_len <= len_high)%nat /\
    sail_exception_outcome ctx = HTrap false (exception_code ExcLoadAccessFault) target /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros board cfg handle mem bus eff width second va_high len_low len_high target ctx outcome
    Hsize Hfirst Hsplit Hactive Hpriv Hgva Hpaging Hsrc_low Hwalk_low Htranslate_low
    Htable_low Hhtif Hpmp_low Hlegal Hallow Hrange Hsrc_high Hwalk_high Htranslate_high
    Htable_high Hhtif_high Hpmp_high Hrange_high Hdeny Hfault_paging.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hlen_low_Z : Z.of_nat len_low = first).
  { unfold len_low. apply Z2Nat.id. lia. }
  assert (Hlen_high_Z : Z.of_nat len_high = second).
  { unfold len_high. apply Z2Nat.id. unfold second. lia. }
  assert (Hlen_low : (1 <= len_low <= 8)%nat).
  { split; apply Nat2Z.inj_le; rewrite Hlen_low_Z; lia. }
  destruct (scalar_exact_board_ram_range_permissions ram_size mid pa_low len_low false
    Hsize Hlen_low Hrange Htable_low) as (Hpma_low & Hsail_pma_low & Hnowrap & Hclint & Hsig).
  destruct (scalar_translated_ram_range_agrees board cfg translate_addr_direct cs priv tlb mid_tlb
    s mid rom ram va pa_low len_low ai pma_ram_attrs walk_low translate_low Hlen_low Hpriv Hsrc_low
    Htranslate_low Hsail_pma_low Hpma_low eq_refl Hpmp_low Hlegal Hallow Hrange Hnowrap Hhtif Hclint Hsig)
    as (reads_low & trail_low & Hsource_reads_low & Hreads_low & Hread_low).
  set (low := Z_to_bv (Z.to_N (8 * first))
    (little_endian_to_bv 8 (mem_read_bytes ram pa_low len_low))).
  pose proof
    (ScalarAccessBoardExactPmaTwoFragmentRamLoad.scalar_ram_read_fragment_at_width
      board (s, mem) (mid, mem) ram va pa_low ai len_low first _ Hlen_low_Z Hread_low)
    as Hread_low_width.
  assert (Hlen_high : (1 <= len_high <= 8)%nat).
  { split; apply Nat2Z.inj_le; rewrite Hlen_high_Z; unfold second; lia. }
  destruct (ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmpFault.scalar_exact_board_load_fragment_pmp_denied_served
    ram_size cs priv mid_tlb final_tlb mid translated rom ram va_high pa_high fault
    len_high [] ai walk_high translate_high fault_paging
    Hsize Hlen_high Htable_high Hhtif_high Hpriv Hgva Hpmp_high Hlegal Hrange_high Hdeny
    Hsrc_high Hwalk_high Htranslate_high Hfault_paging)
    as (reads_high & prefix_len & thigh & Hhigh_range & Hhigh_bus & Hhigh_success &
      Hhigh_bytes & Hhigh_prefix & Hread_high).
  change (sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va_high) (Z.of_nat len_high) (ST.Load ST.Data)
      ai false false false)
    (mid, mem) (Values.Err outcome) (translated, mem) thigh) in Hread_high.
  rewrite Hlen_high_Z in Hread_high.
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hplan).
  fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
  assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hmisaligned : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate Hplan. }
  assert (Hsource : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w)
    ((walk_low ++ reads_low) ++ (walk_high ++ reads_high)) (LoadFault ExcLoadAccessFault target final_tlb)).
  { rewrite Hactive, Hplan.
    exact (ScalarAccessVirtualRamReadSplit.scalar_read_ranges_cons_success
      translate_addr_direct cfg cs priv [] tlb mid_tlb va len_low (walk_low ++ reads_low)
      (mem_read_bytes ram pa_low len_low) [(va_high, len_high)] (walk_high ++ reads_high)
      (LoadFault ExcLoadAccessFault target final_tlb) Hsource_reads_low Hhigh_range). }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hpre as [pre Hpre].
  exists reads_low, reads_high, prefix_len, (pre ++ paging_trace ++ (translate_low ++ trail_low) ++ thigh).
  cbn beta zeta. split; [exact Hsource |]. split.
  - apply (proj2 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
      tlb va w ((walk_low ++ reads_low) ++ (walk_high ++ reads_high)) (LoadFault ExcLoadAccessFault target final_tlb)
      eq_refl Hmisaligned)). exact Hsource.
  - split.
    + eapply bus_txns_step_append; [eapply bus_txns_step_append |]; eassumption.
    + split.
      * apply Forall_app. split; [eapply scalar_direct_read_ranges_success_trace; exact Hsource_reads_low
          | exact Hhigh_success].
      * split; [exact Hhigh_bytes|]. split; [exact Hhigh_prefix|]. split.
        -- exact (scalar_address_exception_outcome _ _ _ ScalarAccessLoad).
        -- exact (sail_vmem_read_addr_two_fragments_high_fault handle
             ltac:(intros T e [regs memory]; reflexivity) (ST.Virtaddr va) w ai first
             (ST.Physaddr pa_low) low (s, mem) (mid, mem) (translated, mem) current outcome
             pre paging_trace (translate_low ++ trail_low) thigh Hfirst Hpre
             ltac:(apply MemComposition.memory_trigger_before_disabled)
             eq_refl Hsplit Hpaging Hread_low_width Hread_high).
Qed.

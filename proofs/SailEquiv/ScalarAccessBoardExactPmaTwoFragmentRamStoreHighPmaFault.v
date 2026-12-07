(** * Commit the exact low RAM bytes before a high STORE PMA denial *)
From Stdlib Require Import List ZArith Lia Ring.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement HartStateEquiv
  PmpEquiv Sv39EquivPmpScan ScalarAccessWriteBytes ScalarAccessCheckedRamWrite
  ScalarAccessVirtualWrite ScalarAccessTranslatedRamWrite ScalarAccessVirtualRamStoreSplitFault
  ScalarAccessOrdinaryTrapHandler ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamRange
  ScalarAccessSourceRamTrace RamChunks ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad
  ScalarAccessMisalignedRam ScalarAccessWriteRangeSource ScalarAccessBoardExactPmaTwoFragmentRamStoreFault
  ScalarAccessBoardExactPmaStoreFragmentDenial.

Import ListNotations.
Open Scope Z_scope.

(** This is the committed low write and the RAM input to either high
    translation or its following physical access. *)
Theorem scalar_exact_board_split_store_low_ram_fragment
    ram_size cs priv tlb mid_tlb s mid rom ram va pa_low w first ai
    (data : mword (8 * width_bytes_Z w)) walk_low translate_low :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z w in
  let len_low := Z.to_nat first in
  let bytes := bv_to_little_endian width 8 (bv_unsigned data) in
  let low_bytes := firstn len_low bytes in
  let low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes in
  let mid_ram := mem_write_bytes ram pa_low low_bytes in
  let mid_mem := mkSailPhysicalMemory rom mid_ram in
  0 < ram_size <= 0x80000000 ->
  0 < first < width ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa_low, ST.PBMT_PMA, tt)) (mid, mem) translate_low ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) mid =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) mid = None ->
  R_pmp cs mid ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len_low pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len_low = true ->
  exists trace,
    pma_check_range cfg pa_low (Z.of_nat len_low) AccStore false false = Some pma_ram_attrs /\
    bus_txns_step bus (scalar_drain_txns low_buffer) ram mid_ram /\
    sail_run handle
      (Sail.translate_and_write_value (ST.Virtaddr va) first (scalar_virtual_store_piece width data 0 first)
        (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Ok true) (mid, mid_mem) trace.
Proof.
  intros board cfg handle mem bus eff width len_low bytes low_bytes low_buffer mid_ram mid_mem
    Hsize Hfirst Hpriv Hsrc_low Htranslate_low Htable Hhtif Hpmp Hlegal Hallow Hrange.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hlen_Z : Z.of_nat len_low = first).
  { unfold len_low. apply Z2Nat.id. lia. }
  assert (Hlen : (1 <= len_low <= 8)%nat).
  { split; apply Nat2Z.inj_le; rewrite Hlen_Z; lia. }
  destruct (scalar_exact_board_ram_range_permissions ram_size mid pa_low len_low true
    Hsize Hlen Hrange Htable) as (Hpma & Hsail_pma & Hnowrap & Hclint & Hsig).
  assert (Hlow_fragment : forall value : mword (8 * first),
    exists trace,
      bus_txns_step bus (scalar_drain_txns
        (sbuf_enqueue_bytes_aux pa_low (bv_to_little_endian first 8 (bv_unsigned value))))
        ram (mem_write_bytes ram pa_low (bv_to_little_endian first 8 (bv_unsigned value))) /\
      sail_run handle
        (Sail.translate_and_write_value (ST.Virtaddr va) first value (ST.Store ST.Data)
          ai false false false)
        (s, mem) (Values.Ok true)
        (mid, mkSailPhysicalMemory rom
          (mem_write_bytes ram pa_low (bv_to_little_endian first 8 (bv_unsigned value))))
        trace).
  { rewrite <- Hlen_Z. intro value.
    destruct (scalar_translated_ram_store_range_agrees board cfg translate_addr_direct
      cs priv tlb mid_tlb s mid rom ram va pa_low len_low value ai pma_ram_attrs walk_low translate_low
      Hlen Hpriv Hsrc_low Htranslate_low Hsail_pma Hpma eq_refl Hpmp Hlegal Hallow
      Hrange Hnowrap Hhtif Hclint Hsig) as (t_low & _ & Hdrain & Hrun).
    exists (translate_low ++ t_low). now split. }
  destruct (Hlow_fragment (scalar_virtual_store_piece width data 0 first)) as (trace & Hdrain & Hrun).
  rewrite scalar_split_store_low_piece_bytes in Hdrain, Hrun by exact Hfirst.
  exists trace. exact (conj Hpma (conj Hdrain Hrun)).
Qed.

Theorem scalar_exact_board_two_fragment_store_high_pma_denied
    ram_size cs priv tlb mid_tlb final_tlb s mid final rom ram va pa_low pa_high w first ai
    (data : mword (8 * width_bytes_Z w)) walk_low walk_high
    paging_trace translate_low translate_high fault_paging_trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat second in
  let bytes := bv_to_little_endian width 8 (bv_unsigned data) in
  let low_bytes := firstn len_low bytes in
  let low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes in
  let mid_ram := mem_write_bytes ram pa_low low_bytes in
  let mid_mem := mkSailPhysicalMemory rom mid_ram in
  let txns := walk_low ++ scalar_drain_txns low_buffer ++ walk_high in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va_high in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg final, ctx, sail_pc final) in
  0 < ram_size <= 0x80000000 ->
  is_aligned va w = false ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) paging_trace ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
  bus_txns_step bus walk_low ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa_low, ST.PBMT_PMA, tt)) (mid, mem) translate_low ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) mid =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) mid = None ->
  R_pmp cs mid ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len_low pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len_low = true ->
  translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high final_tlb) ->
  bus_txns_step bus walk_high mid_ram mid_ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va_high) (ST.Store ST.Data) (pmp_sail_priv eff))
    (mid, mid_mem) (Values.Ok (ST.Physaddr pa_high, ST.PBMT_PMA, tt)) (final, mid_mem) translate_high ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) final =
    scalar_exact_board_pma_regions ram_size ->
  R_pmp cs final ->
  pma_check_range cfg pa_high second AccStore false false = None ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (final, mid_mem) true (final, mid_mem) fault_paging_trace ->
  exists trace,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes txns
      (StoreFault ExcStoreAccessFault va_high [] final_tlb) /\
    bus_txns_step bus (scalar_drain_txns low_buffer) ram mid_ram /\
    bus_txns_step bus txns ram mid_ram /\
    Forall scalar_ram_load_store_success txns /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (final, mid_mem) trace.
Proof.
  intros board cfg handle mem bus eff width second va_high len_low len_high bytes low_bytes low_buffer
    mid_ram mid_mem txns ctx outcome Hsize Hmisalign Hfirst Hsplit Hactive Hpriv Hgva Hpaging Hsrc_low Hwalk_low
    Htranslate_low Htable_low Hhtif_low Hpmp_low Hlegal Hallow Hrange_low
    Hsrc_high Hwalk_high Htranslate_high Htable_high Hpmp_high Hpma_high Hfault_paging.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hsecond : 0 < second <= 8) by (unfold second; lia).
  assert (Hlen_high : Z.of_nat len_high = second) by (unfold len_high; apply Z2Nat.id; lia).
  destruct (scalar_exact_board_split_store_low_ram_fragment ram_size cs priv tlb mid_tlb s mid
    rom ram va pa_low w first ai data walk_low translate_low
    Hsize Hfirst Hpriv Hsrc_low Htranslate_low Htable_low Hhtif_low Hpmp_low Hlegal Hallow Hrange_low)
    as (tlow & Hpma_low & Hdrain & Hwrite_low).
  assert (Hfault_page : sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (final, mid_mem) (translation_active cs eff) (final, mid_mem) fault_paging_trace).
  { now rewrite Hactive. }
  destruct (scalar_exact_board_translated_store_fragment_pma_denied ram_size cs priv mid_tlb final_tlb
    mid final rom mid_ram va_high pa_high second ai (scalar_virtual_store_piece width data first second)
    walk_high translate_high fault_paging_trace Hsize Hsecond Htable_high Hpriv Hgva Hpmp_high Hlegal
    Hpma_high Hsrc_high Htranslate_high Hfault_page)
    as (thigh & Hwrite_high).
  assert (Hhigh : scalar_write_ranges translate_addr_direct cfg cs priv [] mid_tlb
    [(va_high, len_high)] (skipn len_low bytes) walk_high (StoreFault ExcStoreAccessFault va_high [] final_tlb)).
  { eapply ScalarWriteRangesPmaFault; [exact Hsrc_high|now rewrite Hlen_high]. }
  pose proof (scalar_ram_write_range_prepend translate_addr_direct cfg cs priv tlb va pa_low len_low
    mid_tlb pma_ram_attrs bytes [(va_high, len_high)] walk_low walk_high
    (StoreFault ExcStoreAccessFault va_high [] final_tlb)
    Hsrc_low Hpma_low eq_refl Hallow) as Hprepend.
  cbv zeta in Hprepend. fold low_bytes low_buffer in Hprepend.
  cbn [scalar_commit_fragment fst snd] in Hprepend.
  specialize (Hprepend Hhigh).
  assert (Hsource : store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes txns
    (StoreFault ExcStoreAccessFault va_high [] final_tlb)).
  { destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hshape).
    fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
    assert (Hpositive : (0 <? second) = true) by (apply Z.ltb_lt; lia).
    rewrite Hpositive in Hshape. cbn [andb] in Hshape.
    apply (proj2 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
      tlb va w bytes txns (StoreFault ExcStoreAccessFault va_high [] final_tlb) eq_refl Hmisalign)).
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) bytes txns
      (StoreFault ExcStoreAccessFault va_high [] final_tlb)).
    now rewrite Hactive, Hshape. }
  assert (Hbus : bus_txns_step bus txns ram mid_ram).
  { unfold txns. apply bus_txns_step_append with (s1 := ram); [exact Hwalk_low|].
    now apply bus_txns_step_append with (s1 := mid_ram). }
  assert (Htrace : Forall scalar_ram_load_store_success txns).
  { unfold txns. apply Forall_app. split.
    - exact (scalar_direct_success_translation_load_store_trace
        cfg cs tlb priv AccStore va walk_low pa_low mid_tlb Hsrc_low).
    - apply Forall_app. split; [apply scalar_drain_trace_succeeds|].
      exact (scalar_direct_success_translation_load_store_trace
        cfg cs mid_tlb priv AccStore va_high walk_high pa_high final_tlb Hsrc_high). }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as [pre Hpre].
  exists (pre ++ paging_trace ++ tlow ++ thigh).
  refine (conj Hsource (conj Hdrain (conj Hbus (conj Htrace _)))).
  exact (sail_vmem_write_addr_two_fragments handle ltac:(intros T e [regs memory]; reflexivity)
    (ST.Virtaddr va) w ai first data (s, mem) (mid, mid_mem) (final, mid_mem) current
    (Values.Err outcome) pre paging_trace tlow thigh Hfirst Hpre
    ltac:(apply MemComposition.memory_trigger_before_disabled)
    eq_refl Hsplit Hpaging Hwrite_low Hwrite_high).
Qed.

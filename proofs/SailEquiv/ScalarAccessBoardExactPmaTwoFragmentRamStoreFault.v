(** * Commit the exact low RAM bytes before a high STORE translation fault *)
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
  ScalarAccessSourceRamTrace ScalarAccessBoardSourceTranslationFault.

Import ListNotations.
Open Scope Z_scope.

(** The generated low fragment selects exactly the bytes committed by the
    first source fragment. *)
Lemma scalar_split_store_low_piece_bytes width first (data : mword (8 * width)) :
  0 < first < width ->
  bv_to_little_endian first 8 (bv_unsigned (scalar_virtual_store_piece width data 0 first)) =
  firstn (Z.to_nat first) (bv_to_little_endian width 8 (bv_unsigned data)).
Proof.
  intro Hfit.
  set (n := Z.to_nat width).
  set (k := Z.to_nat first).
  assert (Hn : Z.of_nat n = width) by (unfold n; apply Z2Nat.id; lia).
  assert (Hk : Z.of_nat k = first) by (unfold k; apply Z2Nat.id; lia).
  clearbody n k. subst width first.
  unfold scalar_virtual_store_piece.
  replace (8 * (0 + Z.of_nat k) - 1) with (8 * (0 + 1) * Z.of_nat k - 1) by ring.
  replace (8 * 0) with (8 * 0 * Z.of_nat k) by ring.
  rewrite scalar_write_subrange_extract by lia.
  change (Z.to_N (8 * 0 * Z.of_nat k)) with 0%N.
  set (suffix := (n - k)%nat).
  assert (Hsum : n = (0 + k + suffix)%nat) by (unfold suffix; lia).
  clearbody suffix. clear Hfit. subst n.
  unfold MachineWord.Z_idx.
  change (bv (Z.to_N (8 * Z.of_nat (0 + k + suffix)))) in data.
  rewrite (ScalarAccessCheckedRamWrite.scalar_write_width_index k).
  remember (Z.to_N (8 * Z.of_nat (0 + k + suffix))) as bits eqn:Hbits in data |- *.
  rewrite ScalarAccessCheckedRamWrite.scalar_write_width_index in Hbits. subst bits.
  exact (scalar_store_extract_byte_slice 0 k suffix data).
Qed.

Theorem scalar_exact_board_two_fragment_store_high_translation_fault
    ram_size cs priv tlb mid_tlb s mid final rom ram va pa_low w first ai
    (data : mword (8 * width_bytes_Z w)) exc exception
    walk_low walk_high paging_trace translate_low translate_high :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let bus := ram_bus_step base size in
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let bytes := bv_to_little_endian width 8 (bv_unsigned data) in
  let low_bytes := firstn len_low bytes in
  let low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes in
  let mid_ram := mem_write_bytes ram pa_low low_bytes in
  let mid_mem := mkSailPhysicalMemory rom mid_ram in
  let txns := walk_low ++ scalar_drain_txns low_buffer ++ walk_high in
  let ctx := scalar_address_exception_context exception va_high in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg final, ctx, sail_pc final) in
  0 < ram_size <= 0x80000000 ->
  is_aligned va w = false ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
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
  sail_physical_byte_range base size pa_low len_low = true ->
  translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransFault exc) ->
  bus_txns_step bus walk_high mid_ram mid_ram ->
  scalar_address_exception exc exception ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va_high) (ST.Store ST.Data) (pmp_sail_priv eff))
    (mid, mid_mem) (Values.Err (ctx, tt)) (final, mid_mem) translate_high ->
  exists trace,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes txns
      (StoreFault exc va_high [] mid_tlb) /\
    bus_txns_step bus (scalar_drain_txns low_buffer) ram mid_ram /\
    bus_txns_step bus txns ram mid_ram /\
    Forall scalar_ram_load_store_success txns /\
    sail_exception_outcome ctx = HTrap false (exception_code exc) va_high /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (final, mid_mem) trace.
Proof.
  intros board cfg handle mem base size bus eff width second va_high len_low bytes low_bytes low_buffer
    mid_ram mid_mem txns ctx outcome Hsize Hmisalign Hfirst Hsplit Hactive Hpriv Hpaging Hsrc_low Hwalk_low
    Htranslate_low Htable Hhtif Hpmp Hlegal Hallow Hrange Hsrc_high Hwalk_high Hkind Htranslate_high.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hlen_Z : Z.of_nat len_low = first).
  { unfold len_low. apply Z2Nat.id. lia. }
  assert (Hlen : (1 <= len_low <= 8)%nat).
  { split; apply Nat2Z.inj_le; rewrite Hlen_Z; lia. }
  destruct (scalar_exact_board_ram_range_permissions ram_size mid pa_low len_low true
    Hsize Hlen Hrange Htable) as (Hpma & Hsail_pma & Hnowrap & Hclint & Hsig).
  assert (Hlow_fragment : forall value : mword (8 * first),
    exists t_low,
      sail_run handle
        (Sail.translate_and_write_value (ST.Virtaddr va) first value (ST.Store ST.Data)
          ai false false false)
        (s, mem) (Values.Ok true)
        (mid, mkSailPhysicalMemory rom
          (mem_write_bytes ram pa_low (bv_to_little_endian first 8 (bv_unsigned value))))
        (translate_low ++ t_low)).
  { rewrite <- Hlen_Z. intro value.
    destruct (scalar_translated_ram_store_range_agrees board cfg translate_addr_direct
      cs priv tlb mid_tlb s mid rom ram va pa_low len_low value ai pma_ram_attrs walk_low translate_low
      Hlen Hpriv Hsrc_low Htranslate_low Hsail_pma Hpma eq_refl Hpmp Hlegal Hallow
      Hrange Hnowrap Hhtif Hclint Hsig) as (t_low & _ & _ & Hrun).
    now exists t_low. }
  destruct (Hlow_fragment (scalar_virtual_store_piece width data 0 first)) as (t_low & Hrun_low).
  rewrite scalar_split_store_low_piece_bytes in Hrun_low by exact Hfirst.
  change (sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) first (scalar_virtual_store_piece width data 0 first)
      (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Ok true) (mid, mid_mem) (translate_low ++ t_low)) in Hrun_low.
  pose proof Hrange as Hbounds. unfold sail_physical_byte_range in Hbounds.
  apply bool_decide_eq_true_1 in Hbounds as [Hlo Hhi].
  change (pma_check_range cfg pa_low (Z.of_nat len_low) AccStore false false = Some pma_ram_attrs) in Hpma.
  rewrite Hlen_Z in Hpma, Hhi, Hnowrap.
  assert (Hlabel : sail_exception_outcome ctx = HTrap false (exception_code exc) va_high).
  { exact (scalar_address_exception_outcome _ _ _ Hkind). }
  rewrite <- Hpriv in Htranslate_high.
  destruct (scalar_virtual_ram_store_high_translation_fault_agrees board cfg translate_addr_direct
    cs priv tlb mid_tlb s mid final rom ram va pa_low w first ai pma_ram_attrs
    data exc ctx walk_low walk_high paging_trace (translate_low ++ t_low) translate_high
    eq_refl Hmisalign Hfirst Hsplit Hactive Hpaging Hsrc_low Hpma eq_refl Hallow Hlo Hhi Hnowrap
    Hwalk_low Hrun_low Hsrc_high Hwalk_high Htranslate_high Hlabel)
    as (pre & high_trap & Hsource & Hdrain & Hbus & _ & Hrun).
  exists (pre ++ paging_trace ++ (translate_low ++ t_low) ++ translate_high ++ high_trap).
  split; [exact Hsource |]. split; [exact Hdrain |]. split; [exact Hbus |].
  split.
  - unfold txns. apply Forall_app. split.
    + exact (scalar_direct_success_translation_load_store_trace
        cfg cs tlb priv AccStore va walk_low pa_low mid_tlb Hsrc_low).
    + apply Forall_app. split.
      * exact (scalar_drain_trace_succeeds low_buffer).
      * exact (scalar_sail_board_fault_translation_trace_success ram_size 0 cs mid_tlb priv
          AccStore va_high walk_high exc mid_ram Hsize Hsrc_high Hwalk_high).
  - exact (conj Hlabel Hrun).
Qed.

(** * Commit both fragments of a cross-page RAM STORE in source/Sail order *)
From Stdlib Require Import List ZArith Lia Ring Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord TypeCasts Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan
  MemComposition RamChunks ScalarAccessWriteBytes ScalarAccessCheckedRamWrite ScalarAccessVirtualWrite
  ScalarAccessTranslatedRamWrite ScalarAccessWriteRangeSource ScalarAccessSourceGeometry
  ScalarAccessMisalignedRam ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamRange
  ScalarAccessBoardExactPmaTwoFragmentRamStoreFault ScalarAccessSourceRamTrace.

Import ListNotations.
Open Scope Z_scope.

(** The high generated slice is the remaining payload after the low bytes. *)
Lemma scalar_split_store_high_piece_bytes width first (data : mword (8 * width)) :
  let second := width - first in
  0 < first < width ->
  bv_to_little_endian second 8 (bv_unsigned (scalar_virtual_store_piece width data first second)) =
  skipn (Z.to_nat first) (bv_to_little_endian width 8 (bv_unsigned data)).
Proof.
  cbv zeta. intros Hfit.
  assert (Hextract :
    scalar_virtual_store_piece width data first (width - first) =
    @bv_extract (Z.to_N (8 * width)) (Z.to_N (8 * first)) (Z.to_N (8 * (width - first))) data).
  { unfold scalar_virtual_store_piece, subrange_vec_dec.
    replace (8 * (first + (width - first)) - 1 - 8 * first + 1)
      with (8 * (width - first)) by ring.
    rewrite autocast_refl. symmetry. apply to_word_idx_cast. lia. }
  rewrite Hextract.
  set (low := Z.to_nat first).
  set (high := Z.to_nat (width - first)).
  assert (Hlow : first = Z.of_nat low) by (unfold low; rewrite Z2Nat.id; lia).
  assert (Hsum : width = Z.of_nat (low + high + 0))
    by (unfold low, high; rewrite !Nat2Z.inj_add, !Z2Nat.id; lia).
  clearbody low high. clear Hextract. subst width first.
  replace (Z.of_nat (low + high + 0) - Z.of_nat low)
    with (Z.of_nat high) by (rewrite !Nat2Z.inj_add; lia).
  unfold MachineWord.Z_idx.
  change (bv (Z.to_N (8 * Z.of_nat (low + high + 0)))) in data.
  rewrite (ScalarAccessCheckedRamWrite.scalar_write_width_index low).
  rewrite (ScalarAccessCheckedRamWrite.scalar_write_width_index high).
  remember (Z.to_N (8 * Z.of_nat (low + high + 0))) as bits eqn:Hbits in data |- *.
  rewrite ScalarAccessCheckedRamWrite.scalar_write_width_index in Hbits. subst bits.
  set (payload := scalar_store_payload_bytes (low + high + 0) data).
  change (bv_to_little_endian (Z.of_nat high) 8
    (bv_unsigned (bv_extract (8 * N.of_nat low) (8 * N.of_nat high) data)) =
    skipn low payload).
  rewrite (scalar_store_extract_byte_slice low high 0 data). fold payload.
  apply firstn_all2. rewrite length_skipn. unfold payload.
  rewrite scalar_store_payload_bytes_length. lia.
Qed.

(** The source data trace drains the low fragment before the second walk.
    The second source bus and generated translation both use that updated
    RAM, including when the low write modifies the second walk's PTE. *)
Theorem scalar_exact_board_two_fragment_misaligned_ram_store
    ram_size cs priv tlb mid_tlb final_tlb s mid final rom ram va pa_low pa_high w first ai
    (data : mword (8 * width_bytes_Z w)) walk_low walk_high
    paging_trace translate_low translate_high :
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
  let len_high := Z.to_nat second in
  let bytes := bv_to_little_endian width 8 (bv_unsigned data) in
  let low_bytes := firstn len_low bytes in
  let high_bytes := skipn len_low bytes in
  let low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes in
  let high_buffer := sbuf_enqueue_bytes_aux pa_high high_bytes in
  let mid_ram := mem_write_bytes ram pa_low low_bytes in
  let mid_mem := mkSailPhysicalMemory rom mid_ram in
  let final_ram := mem_write_bytes mid_ram pa_high high_bytes in
  let txns := walk_low ++ scalar_drain_txns low_buffer ++ walk_high in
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
  translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high final_tlb) ->
  bus_txns_step bus walk_high mid_ram mid_ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va_high) (ST.Store ST.Data) (pmp_sail_priv eff))
    (mid, mid_mem) (Values.Ok (ST.Physaddr pa_high, ST.PBMT_PMA, tt)) (final, mid_mem) translate_high ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) final =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) final = None ->
  R_pmp cs final ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high len_high pma_ram_attrs) = None ->
  sail_physical_byte_range base size pa_high len_high = true ->
  exists trace,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes txns
      (StoreOk high_buffer final_tlb) /\
    bus_txns_step bus (scalar_drain_txns low_buffer) ram mid_ram /\
    bus_txns_step bus txns ram mid_ram /\
    bus_txns_step bus (scalar_drain_txns high_buffer) mid_ram final_ram /\
    bus_txns_step bus (txns ++ scalar_drain_txns high_buffer) ram final_ram /\
    Forall scalar_ram_load_store_success (txns ++ scalar_drain_txns high_buffer) /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Ok true) (final, mkSailPhysicalMemory rom final_ram) trace.
Proof.
  intros board cfg handle mem base size bus eff width second va_high len_low len_high
    bytes low_bytes high_bytes low_buffer high_buffer mid_ram mid_mem final_ram txns
    Hsize Hmisalign Hfirst Hsplit Hactive Hpriv Hpaging Hsrc_low Hwalk_low Htranslate_low
    Htable_low Hhtif_low Hpmp_low Hlegal Hallow_low Hrange_low Hsrc_high Hwalk_high Htranslate_high
    Htable_high Hhtif_high Hpmp_high Hallow_high Hrange_high.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hlen_low_Z : Z.of_nat len_low = first).
  { unfold len_low. apply Z2Nat.id. lia. }
  assert (Hlen_high_Z : Z.of_nat len_high = second).
  { unfold len_high. apply Z2Nat.id. unfold second. lia. }
  assert (Hlen_low : (1 <= len_low <= 8)%nat).
  { split; apply Nat2Z.inj_le; rewrite Hlen_low_Z; lia. }
  assert (Hlen_high : (1 <= len_high <= 8)%nat).
  { split; apply Nat2Z.inj_le; rewrite Hlen_high_Z; unfold second; lia. }
  destruct (scalar_exact_board_ram_range_permissions ram_size mid pa_low len_low true
    Hsize Hlen_low Hrange_low Htable_low)
    as (Hpma_low & Hsail_pma_low & Hnowrap_low & Hclint_low & Hsig_low).
  destruct (scalar_exact_board_ram_range_permissions ram_size final pa_high len_high true
    Hsize Hlen_high Hrange_high Htable_high)
    as (Hpma_high & Hsail_pma_high & Hnowrap_high & Hclint_high & Hsig_high).
  assert (Hlow_fragment : forall value : mword (8 * first),
    exists t_low,
      bus_txns_step bus (scalar_drain_txns
        (sbuf_enqueue_bytes_aux pa_low (bv_to_little_endian first 8 (bv_unsigned value))))
        ram (mem_write_bytes ram pa_low (bv_to_little_endian first 8 (bv_unsigned value))) /\
      sail_run handle
        (Sail.translate_and_write_value (ST.Virtaddr va) first value (ST.Store ST.Data)
          ai false false false)
        (s, mem) (Values.Ok true)
        (mid, mkSailPhysicalMemory rom
          (mem_write_bytes ram pa_low (bv_to_little_endian first 8 (bv_unsigned value))))
        (translate_low ++ t_low)).
  { rewrite <- Hlen_low_Z. intro value.
    destruct (scalar_translated_ram_store_range_agrees board cfg translate_addr_direct
      cs priv tlb mid_tlb s mid rom ram va pa_low len_low value ai pma_ram_attrs walk_low translate_low
      Hlen_low Hpriv Hsrc_low Htranslate_low Hsail_pma_low Hpma_low eq_refl Hpmp_low Hlegal Hallow_low
      Hrange_low Hnowrap_low Hhtif_low Hclint_low Hsig_low) as (t_low & _ & Hdrain & Hrun).
    exists t_low. now split. }
  assert (Hhigh_fragment : forall value : mword (8 * second),
    let payload := bv_to_little_endian second 8 (bv_unsigned value) in
    let buffer := sbuf_enqueue_bytes_aux pa_high payload in
    let after := mem_write_bytes mid_ram pa_high payload in
    exists t_high,
      scalar_write_ranges translate_addr_direct cfg cs priv [] mid_tlb [(va_high, len_high)]
        payload walk_high (StoreOk buffer final_tlb) /\
      bus_txns_step bus (scalar_drain_txns buffer) mid_ram after /\
      sail_run handle
        (Sail.translate_and_write_value (ST.Virtaddr va_high) second value (ST.Store ST.Data)
          ai false false false)
        (mid, mid_mem) (Values.Ok true) (final, mkSailPhysicalMemory rom after)
        (translate_high ++ t_high)).
  { rewrite <- Hlen_high_Z. intros value payload buffer after.
    exact (scalar_translated_ram_store_range_agrees board cfg translate_addr_direct
      cs priv mid_tlb final_tlb mid final rom mid_ram va_high pa_high len_high value
      ai pma_ram_attrs walk_high translate_high Hlen_high Hpriv Hsrc_high Htranslate_high
      Hsail_pma_high Hpma_high eq_refl Hpmp_high Hlegal Hallow_high Hrange_high Hnowrap_high
      Hhtif_high Hclint_high Hsig_high). }
  destruct (Hlow_fragment (scalar_virtual_store_piece width data 0 first)) as (t_low & Hdrain_low & Hrun_low).
  rewrite scalar_split_store_low_piece_bytes in Hdrain_low, Hrun_low by exact Hfirst.
  set (high_word := scalar_virtual_store_piece width data first second).
  set (high_payload := bv_to_little_endian second 8 (bv_unsigned high_word)).
  destruct (Hhigh_fragment high_word)
    as (t_high & Hsource_high & Hdrain_high & Hrun_high).
  change (scalar_write_ranges translate_addr_direct cfg cs priv [] mid_tlb [(va_high, len_high)]
    high_payload walk_high (StoreOk (sbuf_enqueue_bytes_aux pa_high high_payload) final_tlb))
    in Hsource_high.
  change (bus_txns_step bus (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_high high_payload))
    mid_ram (mem_write_bytes mid_ram pa_high high_payload)) in Hdrain_high.
  change (sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va_high) second high_word (ST.Store ST.Data)
      ai false false false)
    (mid, mid_mem) (Values.Ok true) (final, mkSailPhysicalMemory rom
      (mem_write_bytes mid_ram pa_high high_payload)) (translate_high ++ t_high)) in Hrun_high.
  assert (Hhigh_bytes : high_payload = high_bytes).
  { exact (scalar_split_store_high_piece_bytes width first data Hfirst). }
  rewrite Hhigh_bytes in Hsource_high, Hdrain_high, Hrun_high.
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hab & Hplan).
  fold width in Hab. rewrite Hsplit in Hab. injection Hab as <- <-.
  assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hsource : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w) bytes txns (StoreOk high_buffer final_tlb)).
  { rewrite Hactive, Hplan.
    pose proof (scalar_ram_write_range_prepend translate_addr_direct cfg cs priv tlb
      va pa_low len_low mid_tlb pma_ram_attrs bytes [(va_high, len_high)] walk_low walk_high
      (StoreOk high_buffer final_tlb) Hsrc_low Hpma_low eq_refl Hallow_low) as Hprepend.
    cbv zeta in Hprepend. cbn [scalar_commit_fragment fst snd] in Hprepend.
    exact (Hprepend Hsource_high). }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as [pre Hpre].
  set (trace := pre ++ paging_trace ++ (translate_low ++ t_low) ++ (translate_high ++ t_high)).
  assert (Hrun : sail_run handle
    (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Ok true) (final, mkSailPhysicalMemory rom final_ram) trace).
  { exact (sail_vmem_write_addr_two_fragments handle ltac:(intros T e [regs memory]; reflexivity)
      (ST.Virtaddr va) w ai first data (s, mem) (mid, mid_mem) (final, mkSailPhysicalMemory rom final_ram)
      current (Values.Ok true) pre paging_trace (translate_low ++ t_low) (translate_high ++ t_high)
      Hfirst Hpre ltac:(apply MemComposition.memory_trigger_before_disabled)
      eq_refl Hsplit Hpaging Hrun_low Hrun_high). }
  assert (Hdata_bus : bus_txns_step bus txns ram mid_ram).
  { unfold txns. apply bus_txns_step_append with (s1 := ram); [exact Hwalk_low|].
    now apply bus_txns_step_append with (s1 := mid_ram). }
  assert (Hstore : store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes txns
    (StoreOk high_buffer final_tlb)).
  { exact (proj2 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv [] tlb
      va w bytes txns (StoreOk high_buffer final_tlb) eq_refl Hmisalign) Hsource). }
  exists trace. split; [exact Hstore|]. split; [exact Hdrain_low|]. split; [exact Hdata_bus|].
  split; [exact Hdrain_high|]. split; [eapply bus_txns_step_append; eassumption|].
  split; [|exact Hrun].
  apply Forall_app. split; [|apply scalar_drain_trace_succeeds].
  unfold txns. apply Forall_app. split.
  - exact (scalar_direct_success_translation_load_store_trace
      cfg cs tlb priv AccStore va walk_low pa_low mid_tlb Hsrc_low).
  - apply Forall_app. split; [apply scalar_drain_trace_succeeds|].
    exact (scalar_direct_success_translation_load_store_trace
      cfg cs mid_tlb priv AccStore va_high walk_high pa_high final_tlb Hsrc_high).
Qed.

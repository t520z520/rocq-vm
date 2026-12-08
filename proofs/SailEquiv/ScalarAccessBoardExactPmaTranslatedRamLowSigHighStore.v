(** * A committed RAM low word followed by a translated SIG version-register store *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge RamChunks ScalarAccessExecuteStore
  ScalarAccessWriteRangeSource ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondWord
  ScalarAccessBoardExactPmaClintTranslatedSecondRangeGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondStore
  ScalarAccessBoardExactPmaClintTranslatedHighSigStoreFragment
  ScalarAccessBoardSigStoreRouteFocused.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_ram_low_sig_high_store
    cs priv tlb va second walk_low pa_low tlb_mid walk_high tlb'
    sys sys_walk sys_low sys_high (source : word64) :
  let eff := effective_priv cs priv AccStore in
  let bytes := word_to_le_bytes W8 source in
  let low_buffer := sbuf_enqueue_bytes_aux pa_low (firstn 4 bytes) in
  let pa := scalar_board_sig_version_write_pa_focused in
  let txn_high := (BusStore pa W4 (le_bytes_to_word64 (firstn 4 (firstn 4 (skipn 4 bytes)))),
    BusOk (Z_to_bv 64 0)) in
  let trace := walk_low ++ scalar_drain_txns low_buffer ++ walk_high ++ [txn_high] in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) ->
  pma_check_range cfg pa_low 4 AccStore false false = Some pma_ram_attrs ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low 4 pma_ram_attrs) = None ->
  bus_txns_step bus walk_low sys sys_walk ->
  bus_txns_step bus (scalar_drain_txns low_buffer) sys_walk sys_low ->
  translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high (TransOk pa tlb') ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  bus_txns_step bus walk_high sys_low sys_high ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 bytes trace (StoreOk [] tlb') /\
  bus_txns_step bus trace sys sys_high.
Proof.
  intros eff bytes low_buffer pa txn_high trace Hmis Hactive Hplan Hlow Hpma Hallow_low
    Hroute_low Hdrain Hhigh Hallow_high Hroute_high.
  assert (Hsecond : second = (fst second, 4%nat)).
  { destruct (scalar_paged_w8_first_four_split va second Hplan) as [_ Hshape].
    pose proof (f_equal snd Hshape) as Hlen.
    destruct second as [address len]. cbn in Hlen |- *. now subst len. }
  assert (Hsource_second : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb_mid
    [second] (skipn 4 bytes) (walk_high ++ [txn_high]) (StoreOk [] tlb')).
  { rewrite Hsecond at 1.
    assert (Hchecks : scalar_physical_checks cs eff AccStore pa 4 pma_mmio_attrs = [(pa, W4, true)]).
    { unfold scalar_physical_checks.
      change (scalar_aligned_odd_range pa 4) with false.
      change (scalar_uniform_width pa 4) with W4.
      change ([(bv_add_Z pa 0, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 0) W4 AccStore)] =
        [(pa, W4, true)]).
      now rewrite bv_add_Z_0, Hallow_high. }
    replace (walk_high ++ [txn_high]) with (walk_high ++ [txn_high] ++ []) by now rewrite app_nil_r.
    eapply ScalarWriteRangesNext with (pa := pa) (attrs := pma_mmio_attrs)
      (sbuf' := []) (ts2 := [txn_high]).
    - exact Hhigh.
    - vm_compute. reflexivity.
    - cbv zeta. fold eff. now rewrite Hchecks.
    - cbv zeta. fold eff. rewrite Hchecks.
      exists None, [txn_high]. split; [apply ScalarWriteIoNext, ScalarWriteIoDone|split; reflexivity].
    - constructor. }
  set (part := firstn 4 (skipn 4 bytes)).
  set (value := scalar_store_payload W4 (le_bytes_to_word64 part)).
  assert (Hlength : length part = 4%nat).
  { unfold part, bytes. rewrite length_firstn, length_skipn, length_word_to_le_bytes. reflexivity. }
  assert (Htxn : scalar_board_sig_version_store_txn_focused value = txn_high).
  { change ((BusStore pa W4 (zext64 value), BusOk (Z_to_bv 64 0)) =
      (BusStore pa W4 (le_bytes_to_word64 (firstn 4 part)), BusOk (Z_to_bv 64 0))).
    assert (Hvalue : zext64 value = le_bytes_to_word64 part).
    { unfold value, part, bytes. exact (scalar_clint_translated_high_sig_payload source). }
    rewrite Hvalue. now rewrite firstn_all2 by (rewrite Hlength; apply Nat.le_refl). }
  destruct (scalar_sail_board_sig_version_store_route_append_focused 0x80000000 sys_high [] value
    ltac:(constructor) ltac:(constructor)) as (Hroute & _).
  rewrite Htxn in Hroute.
  split.
  - unfold store_scalar_using. rewrite Hmis.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va W8) bytes trace (StoreOk [] tlb')).
    rewrite Hactive, Hplan.
    exact (scalar_ram_write_range_prepend translate_addr_direct cfg cs priv tlb va pa_low 4
      tlb_mid pma_ram_attrs bytes [second] walk_low (walk_high ++ [txn_high]) (StoreOk [] tlb')
      Hlow Hpma eq_refl Hallow_low Hsource_second).
  - unfold trace. eapply bus_txns_step_append; [exact Hroute_low|].
    eapply bus_txns_step_append; [exact Hdrain|].
    eapply bus_txns_step_append; [exact Hroute_high|exact Hroute].
Qed.

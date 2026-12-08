(** * A committed RAM low word followed by a translated CLINT word *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge RamChunks
  ScalarAccessWriteRangeSource ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondWord
  ScalarAccessBoardExactPmaClintTranslatedSecondRangeGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondStore.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_ram_low_clint_high_store
    cs priv tlb va second walk_low pa_low tlb_mid walk_high pa_high tlb'
    sys sys_walk sys_low sys_high (source : word64) :
  let eff := effective_priv cs priv AccStore in
  let bytes := word_to_le_bytes W8 source in
  let low_buffer := sbuf_enqueue_bytes_aux pa_low (firstn 4 bytes) in
  let payload := le_bytes_to_word64 (firstn 4 (firstn 4 (skipn 4 bytes))) in
  let txn := (BusStore pa_high W4 payload, BusOk (Z_to_bv 64 0)) in
  let trace := walk_low ++ scalar_drain_txns low_buffer ++ walk_high ++ [txn] in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) ->
  pma_check_range cfg pa_low 4 AccStore false false = Some pma_ram_attrs ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low 4 pma_ram_attrs) = None ->
  bus_txns_step bus walk_low sys sys_walk ->
  bus_txns_step bus (scalar_drain_txns low_buffer) sys_walk sys_low ->
  translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high (TransOk pa_high tlb') ->
  scalar_clint_window pa_high 4 ->
  ~ scalar_clint_native_register_rejected pa_high W4 ->
  pmp_check (csr_pmp cs) eff pa_high W4 AccStore = true ->
  bus_txns_step bus walk_high sys_low sys_high ->
  exists offset,
    (offset = 0 /\ pa_high = scalar_clint_word_address ScalarClintWordMsip0 \/
     offset = 0x4000 /\ pa_high = scalar_clint_word_address (ScalarClintWordTimerHalf true false)) /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 bytes trace (StoreOk [] tlb') /\
    bus_txns_step bus trace sys (scalar_clint_translated_word_store_committed sys_high offset payload).
Proof.
  intros eff bytes low_buffer payload txn trace Hmis Hactive Hplan Hlow Hpma Hallow_low
    Hroute_low Hdrain Hhigh Hwindow Haccept Hallow_high Hroute_high.
  pose proof (scalar_paged_second_range_translated_word_width_access cfg cs tlb_mid priv AccStore
    va 4%nat second walk_high pa_high tlb' Hplan Hhigh) as Hwidth_high.
  assert (Hregister : exists offset,
    (offset = 0 /\ pa_high = scalar_clint_word_address ScalarClintWordMsip0 \/
     offset = 0x4000 /\ pa_high = scalar_clint_word_address (ScalarClintWordTimerHalf true false)) /\
    sail_clint_transaction 0x02000000 0xC0000 (fst txn) (sys_clint sys_high) =
      (snd txn, clint_write_reg 1 (sys_clint sys_high) offset W4 payload)).
  { destruct (scalar_clint_translated_accepted_second_word cfg cs tlb_mid priv AccStore va 4%nat
      second walk_high pa_high tlb' Hplan Hhigh Hwindow Haccept) as [Hmsip | Hcmp].
    - exists 0. split; [left; now split |]. unfold txn. rewrite Hmsip. reflexivity.
    - exists 0x4000. split; [right; now split |]. unfold txn. rewrite Hcmp. reflexivity. }
  destruct Hregister as (offset & Hregister & Htransaction).
  destruct (scalar_clint_translated_word_store_success (fst second) pa_high cs priv tlb_mid tlb'
    walk_high sys_low sys_high (skipn 4 bytes) offset
    Hhigh Hwindow Hwidth_high Hallow_high Htransaction Hroute_high) as (Hsource_high & Hroute_write).
  assert (Hsecond : second = (fst second, 4%nat)).
  { destruct (scalar_paged_w8_first_four_split va second Hplan) as [_ Hshape].
    pose proof (f_equal snd Hshape) as Hlen.
    destruct second as [address len]. cbn in Hlen |- *. now subst len. }
  exists offset. split; [exact Hregister|]. split.
  - unfold store_scalar_using. rewrite Hmis.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va W8) bytes trace (StoreOk [] tlb')).
    rewrite Hactive, Hplan.
    assert (Hsource_second : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb_mid
      [second] (skipn 4 bytes) (walk_high ++ [txn]) (StoreOk [] tlb')).
    { rewrite Hsecond at 1. exact Hsource_high. }
    exact (scalar_ram_write_range_prepend translate_addr_direct cfg cs priv tlb va pa_low 4
      tlb_mid pma_ram_attrs bytes [second] walk_low (walk_high ++ [txn]) (StoreOk [] tlb')
      Hlow Hpma eq_refl Hallow_low Hsource_second).
  - unfold trace. eapply bus_txns_step_append; [exact Hroute_low|].
    eapply bus_txns_step_append; [exact Hdrain|exact Hroute_write].
Qed.

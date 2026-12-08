(** * A committed CLINT low word followed by a committed high word *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge RamChunks
  ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStore
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondWord
  ScalarAccessBoardExactPmaClintTranslatedSecondRangeGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Definition scalar_clint_translated_word_store_committed sys offset data :=
  BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
    (clint_write_reg 1 (sys_clint sys) offset W4 data)
    (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys).

Theorem scalar_clint_translated_word_store_success
    va pa cs priv tlb tlb' walk before after bytes offset :
  let eff := effective_priv cs priv AccStore in
  let payload := le_bytes_to_word64 (firstn 4 (firstn 4 bytes)) in
  let txn := (BusStore pa W4 payload, BusOk (Z_to_bv 64 0)) in
  let committed := scalar_clint_translated_word_store_committed after offset payload in
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  scalar_clint_window pa 4 ->
  scalar_uniform_width pa 4%nat = W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  sail_clint_transaction 0x02000000 0xC0000 (fst txn) (sys_clint after) =
    (snd txn, sys_clint committed) ->
  bus_txns_step bus walk before after ->
  scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(va, 4%nat)] bytes
    (walk ++ [txn]) (StoreOk [] tlb') /\
  bus_txns_step bus (walk ++ [txn]) before committed.
Proof.
  intros eff payload txn committed Htranslate Hwindow Hwidth Hallow Htransaction Hwalk.
  split.
  - assert (Hodd : scalar_aligned_odd_range pa 4 = false).
    { unfold scalar_aligned_odd_range. cbn. now rewrite Bool.andb_false_r. }
    assert (Hchecks : scalar_physical_checks cs eff AccStore pa 4 pma_mmio_attrs = [(pa, W4, true)]).
    { unfold scalar_physical_checks. rewrite Hodd, Hwidth.
      change ([(bv_add_Z pa 0, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 0) W4 AccStore)] =
        [(pa, W4, true)]).
      now rewrite bv_add_Z_0, Hallow. }
    replace (walk ++ [txn]) with (walk ++ [txn] ++ []) by now rewrite app_nil_r.
    eapply ScalarWriteRangesNext with (pa := pa) (attrs := pma_mmio_attrs)
      (sbuf' := []) (ts2 := [txn]).
    + exact Htranslate.
    + apply scalar_clint_window_pma; [lia | exact Hwindow | now right].
    + cbv zeta. fold eff. now rewrite Hchecks.
    + cbv zeta. fold eff. rewrite Hchecks.
      exists None, [txn]. split; [apply ScalarWriteIoNext, ScalarWriteIoDone|split; reflexivity].
    + constructor.
  - eapply bus_txns_step_append; [exact Hwalk|].
    eapply BusTxns_Cons with (s1 := committed); [|constructor].
    unfold committed, scalar_clint_translated_word_store_committed.
    destruct after. eapply Route_CLINT.
    + change (range_contains 0x02000000 0xC0000 pa W4 = true).
      now apply bool_decide_true.
    + exact Htransaction.
Qed.

Theorem scalar_exact_board_clint_translated_accepted_two_store_words
    cs priv tlb va second walk_low pa_low tlb_mid walk_high pa_high tlb'
    sys sys_walk after_walk (source : word64) :
  let eff := effective_priv cs priv AccStore in
  let bytes := word_to_le_bytes W8 source in
  let low := le_bytes_to_word64 (firstn 4 (firstn 4 bytes)) in
  let high := le_bytes_to_word64 (firstn 4 (firstn 4 (skipn 4 bytes))) in
  let txn_low := (BusStore pa_low W4 low, BusOk (Z_to_bv 64 0)) in
  let txn_high := (BusStore pa_high W4 high, BusOk (Z_to_bv 64 0)) in
  let written := scalar_clint_translated_word_store_committed sys_walk 0xBFFC low in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) ->
  bus_txns_step bus walk_low sys sys_walk ->
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccStore = true ->
  translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high (TransOk pa_high tlb') ->
  bus_txns_step bus walk_high written after_walk ->
  scalar_clint_window pa_high 4 ->
  ~ scalar_clint_native_register_rejected pa_high W4 ->
  pmp_check (csr_pmp cs) eff pa_high W4 AccStore = true ->
  exists offset,
    let committed := scalar_clint_translated_word_store_committed after_walk offset high in
    (offset = 0 /\ pa_high = scalar_clint_word_address ScalarClintWordMsip0 \/
     offset = 0x4000 /\ pa_high = scalar_clint_word_address (ScalarClintWordTimerHalf true false)) /\
    bv_unsigned pa_low = 0x0200BFFC /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 bytes
      (walk_low ++ txn_low :: walk_high ++ [txn_high]) (StoreOk [] tlb') /\
    bus_txns_step bus (walk_low ++ txn_low :: walk_high ++ [txn_high]) sys committed.
Proof.
  intros eff bytes low high txn_low txn_high written Hva Hactive Hplan Hlow Hwalk_low
    Hwidth_low Hwindow_low Haccept_low Hallow_low Hhigh Hwalk_high Hwindow_high Haccept_high Hallow_high.
  pose proof (scalar_paged_second_range_translated_word_width_access cfg cs tlb_mid priv AccStore
    va 4%nat second walk_high pa_high tlb' Hplan Hhigh) as Hwidth_high.
  assert (Hregister : exists offset,
    (offset = 0 /\ pa_high = scalar_clint_word_address ScalarClintWordMsip0 \/
     offset = 0x4000 /\ pa_high = scalar_clint_word_address (ScalarClintWordTimerHalf true false)) /\
    sail_clint_transaction 0x02000000 0xC0000 (fst txn_high) (sys_clint after_walk) =
      (snd txn_high, clint_write_reg 1 (sys_clint after_walk) offset W4 high)).
  { destruct (scalar_clint_translated_accepted_second_word cfg cs tlb_mid priv AccStore va 4%nat
      second walk_high pa_high tlb' Hplan Hhigh Hwindow_high Haccept_high) as [Hmsip | Hcmp].
    - exists 0. split; [left; now split |].
      unfold txn_high. rewrite Hmsip. reflexivity.
    - exists 0x4000. split; [right; now split |].
      unfold txn_high. rewrite Hcmp. reflexivity. }
  destruct Hregister as (offset & Hregister & Htransaction).
  exists offset. split; [exact Hregister|].
  destruct (scalar_clint_translated_word_store_success (fst second) pa_high cs priv tlb_mid tlb'
    walk_high written after_walk (skipn 4 bytes) offset
    Hhigh Hwindow_high Hwidth_high Hallow_high Htransaction Hwalk_high) as (Hsource_high & Hroute_high).
  assert (Hsecond : second = (fst second, 4%nat)).
  { destruct (scalar_paged_w8_first_four_split va second Hplan) as [_ Hshape].
    pose proof (f_equal snd Hshape) as Hlen.
    destruct second as [address len]. cbn in Hlen |- *. now subst len. }
  assert (Hsource_second : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb_mid
    [second] (skipn 4 bytes) (walk_high ++ [txn_high]) (StoreOk [] tlb')).
  { rewrite Hsecond at 1. exact Hsource_high. }
  exact (scalar_exact_board_clint_translated_accepted_first_store cs priv tlb va W8 4
    second walk_low pa_low tlb_mid sys sys_walk _ (walk_high ++ [txn_high]) (StoreOk [] tlb') source
    Hva Hactive Hplan Hlow Hwalk_low Hwidth_low Hwindow_low Haccept_low Hallow_low Hsource_second Hroute_high).
Qed.

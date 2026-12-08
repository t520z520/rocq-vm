(** * An independently translated high CLINT store word fails after the low commit *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge RamChunks
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStore
  ScalarAccessBoardExactPmaClintTranslatedSecondRangeGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_clint_translated_word_store_fault
    va pa cs priv tlb tlb' walk written after bytes :
  let eff := effective_priv cs priv AccStore in
  let allowed := pmp_check (csr_pmp cs) eff pa W4 AccStore in
  let payload := le_bytes_to_word64 (firstn 4 (firstn 4 bytes)) in
  let suffix := if allowed then [(BusStore pa W4 payload, BusFault)] else [] in
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  scalar_clint_window pa 4 ->
  scalar_uniform_width pa 4%nat = W4 ->
  (allowed = true -> scalar_clint_native_register_rejected pa W4) ->
  bus_txns_step bus walk written after ->
  scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(va, 4%nat)] bytes
    (walk ++ suffix) (StoreFault ExcStoreAccessFault va [] tlb') /\
  bus_txns_step bus (walk ++ suffix) written after.
Proof.
  intros eff allowed payload suffix Htranslate Hwindow Hwidth Hreject Hwalk.
  assert (Hpma : pma_check_range cfg pa 4 AccStore false false = Some pma_mmio_attrs)
    by (apply scalar_clint_window_pma; [lia|exact Hwindow|now right]).
  assert (Hodd : scalar_aligned_odd_range pa 4 = false).
  { unfold scalar_aligned_odd_range. cbn. now rewrite Bool.andb_false_r. }
  assert (Hchecks : scalar_physical_checks cs eff AccStore pa 4%nat pma_mmio_attrs =
    [(pa, W4, allowed)]).
  { unfold scalar_physical_checks. rewrite Hodd, Hwidth.
    change ([(bv_add_Z pa 0, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 0) W4 AccStore)] =
      [(pa, W4, allowed)]).
    now rewrite bv_add_Z_0. }
  assert (Htarget : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
  destruct allowed eqn:Hallowed; unfold suffix; try rewrite Hallowed.
  - unfold allowed in Hallowed. split.
    + rewrite <- Htarget at 2.
      eapply ScalarWriteRangesBusFault with (pa := pa) (attrs := pma_mmio_attrs)
        (ts1 := walk) (ts2 := [(BusStore pa W4 payload, BusFault)]).
      * exact Htranslate.
      * exact Hpma.
      * cbv zeta. fold eff. now rewrite Hchecks.
      * cbv zeta. fold eff. rewrite Hchecks.
        exists (Some pa), [(BusStore pa W4 payload, BusFault)].
        split; [apply ScalarWriteIoFault|split; reflexivity].
    + eapply bus_txns_step_append; [exact Hwalk|].
      destruct after as [harts rom ram clint plic uart blk sig].
      econstructor; [eapply Route_CLINT|constructor].
      * change (range_contains 0x02000000 0xC0000 pa W4 = true).
        apply bool_decide_true. exact Hwindow.
      * change (sail_clint_transaction 0x02000000 0xC0000
          (BusStore pa W4 payload) clint = (BusFault, clint)).
        assert (Hdecode : scalar_clint_native_register_rejected pa W4)
          by (apply Hreject; first [exact Hallowed|reflexivity]).
        unfold sail_clint_transaction, scalar_clint_native_register_rejected in *.
        now rewrite Hdecode.
  - unfold allowed in Hallowed. rewrite app_nil_r. split; [|exact Hwalk].
    rewrite <- Htarget at 2.
    eapply ScalarWriteRangesPmpFault with (pa := pa) (attrs := pma_mmio_attrs).
    + exact Htranslate.
    + exact Hpma.
    + cbv zeta. fold eff. now rewrite Hchecks.
Qed.

Theorem scalar_exact_board_clint_translated_accepted_first_store_high_word_fault
    cs priv tlb va second walk_low pa_low tlb_mid walk_high pa_high tlb'
    sys sys_walk after (source : word64) :
  let eff := effective_priv cs priv AccStore in
  let bytes := word_to_le_bytes W8 source in
  let low := le_bytes_to_word64 (firstn 4 (firstn 4 bytes)) in
  let high := le_bytes_to_word64 (firstn 4 (firstn 4 (skipn 4 bytes))) in
  let txn := (BusStore pa_low W4 low, BusOk (Z_to_bv 64 0)) in
  let allowed_high := pmp_check (csr_pmp cs) eff pa_high W4 AccStore in
  let suffix := if allowed_high then [(BusStore pa_high W4 high, BusFault)] else [] in
  let written := BuildSysState (sys_harts sys_walk) (sys_rom sys_walk) (sys_ram sys_walk)
    (clint_write_reg 1 (sys_clint sys_walk) 0xBFFC W4 low)
    (sys_plic sys_walk) (sys_uart sys_walk) (sys_blk sys_walk) (sys_sig sys_walk) in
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
  bus_txns_step bus walk_high written after ->
  scalar_clint_window pa_high 4 ->
  (allowed_high = true -> scalar_clint_native_register_rejected pa_high W4) ->
  bv_unsigned pa_low = 0x0200BFFC /\
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 bytes
    (walk_low ++ txn :: walk_high ++ suffix) (StoreFault ExcStoreAccessFault (fst second) [] tlb') /\
  bus_txns_step bus (walk_low ++ txn :: walk_high ++ suffix) sys after.
Proof.
  intros eff bytes low high txn allowed_high suffix written Hva Hactive Hplan Hlow Hwalk_low
    Hwidth_low Hwindow_low Haccept Hallow Hhigh Hwalk_high Hwindow_high Hreject.
  pose proof (scalar_paged_second_range_translated_word_width_access cfg cs tlb_mid priv AccStore
    va 4%nat second walk_high pa_high tlb' Hplan Hhigh) as Hwidth_high.
  destruct (scalar_clint_translated_word_store_fault
    (fst second) pa_high cs priv tlb_mid tlb' walk_high written after (skipn 4 bytes)
    Hhigh Hwindow_high Hwidth_high Hreject Hwalk_high) as (Hsource_high & Hroute_high).
  assert (Hsecond : second = (fst second, 4%nat)).
  { destruct (scalar_paged_w8_first_four_split va second Hplan) as [_ Hshape].
    pose proof (f_equal snd Hshape) as Hlen.
    destruct second as [address len]. cbn in Hlen |- *. now subst len. }
  assert (Hsource_second : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb_mid
    [second] (skipn 4 bytes) (walk_high ++ suffix) (StoreFault ExcStoreAccessFault (fst second) [] tlb')).
  { rewrite Hsecond at 1. exact Hsource_high. }
  exact (scalar_exact_board_clint_translated_accepted_first_store cs priv tlb va W8 4
    second walk_low pa_low tlb_mid sys sys_walk after (walk_high ++ suffix)
    (StoreFault ExcStoreAccessFault (fst second) [] tlb') source
    Hva Hactive Hplan Hlow Hwalk_low Hwidth_low Hwindow_low Haccept Hallow
    Hsource_second Hroute_high).
Qed.

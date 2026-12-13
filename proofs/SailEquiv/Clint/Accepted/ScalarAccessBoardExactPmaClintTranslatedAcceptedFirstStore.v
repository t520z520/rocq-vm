(** * Commit a successful first CLINT fragment before servicing the next page *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstWord MemComposition RamChunks.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_accepted_first_store
    cs priv tlb va w len second walk pa tlb' sys sys_walk after later result (source : word64) :
  let eff := effective_priv cs priv AccStore in
  let bytes := word_to_le_bytes w source in
  let payload := le_bytes_to_word64 (firstn 4 (firstn len bytes)) in
  let txn := (BusStore pa W4 payload, BusOk (Z_to_bv 64 0)) in
  let sys_written := BuildSysState (sys_harts sys_walk) (sys_rom sys_walk) (sys_ram sys_walk)
    (clint_write_reg 1 (sys_clint sys_walk) 0xBFFC W4 payload)
    (sys_plic sys_walk) (sys_uart sys_walk) (sys_blk sys_walk) (sys_sig sys_walk) in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys_walk ->
  scalar_uniform_width pa len = W4 ->
  scalar_clint_window pa (width_bytes_Z W4) ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  scalar_write_ranges translate_addr_direct cfg cs priv [] tlb' [second]
    (skipn len bytes) later result ->
  bus_txns_step bus later sys_written after ->
  bv_unsigned pa = 0x0200BFFC /\
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes
    (walk ++ txn :: later) result /\
  bus_txns_step bus (walk ++ txn :: later) sys after.
Proof.
  intros eff bytes payload txn sys_written Hmis Hactive Hplan Htranslate Hwalk
    Hwidth Hwindow Haccept Hallow Hlater Hroute.
  destruct (scalar_clint_translated_accepted_first_word cfg cs priv AccStore tlb va w len
    second walk pa tlb' Hplan Htranslate Hwidth Hwindow Haccept) as [-> [-> Hpa]].
  split; [exact Hpa|]. split.
  - assert (Hodd : scalar_aligned_odd_range pa 4 = false).
    { unfold scalar_aligned_odd_range. cbn. now rewrite Bool.andb_false_r. }
    assert (Hchecks : scalar_physical_checks cs eff AccStore pa 4 pma_mmio_attrs = [(pa, W4, true)]).
    { unfold scalar_physical_checks. rewrite Hodd, Hwidth.
      change ([(bv_add_Z pa 0, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 0) W4 AccStore)] =
        [(pa, W4, true)]).
      now rewrite bv_add_Z_0, Hallow. }
    unfold store_scalar_using. rewrite Hmis.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va W8)
      bytes (walk ++ [txn] ++ later) result).
    rewrite Hactive, Hplan.
    eapply ScalarWriteRangesNext with (pa := pa) (attrs := pma_mmio_attrs)
      (sbuf' := []) (ts2 := [txn]).
    + exact Htranslate.
    + apply scalar_clint_window_pma; [lia | exact Hwindow | now right].
    + cbv zeta. fold eff. now rewrite Hchecks.
    + cbv zeta. fold eff. rewrite Hchecks.
      exists None, [txn]. split; [apply ScalarWriteIoNext, ScalarWriteIoDone|split; reflexivity].
    + exact Hlater.
  - eapply bus_txns_step_append; [exact Hwalk|].
    eapply BusTxns_Cons with (s1 := sys_written); [|exact Hroute].
    unfold sys_written, txn.
    destruct sys_walk as [harts rom ram clint plic uart blk sig].
    eapply Route_CLINT.
    + change (range_contains 0x02000000 0xC0000 pa W4 = true).
      now apply bool_decide_true.
    + change (sail_clint_transaction 0x02000000 0xC0000 (BusStore pa W4 payload) clint =
        (BusOk (Z_to_bv 64 0), clint_write_reg 1 clint 0xBFFC W4 payload)).
      unfold sail_clint_transaction. rewrite Hpa. reflexivity.
Qed.

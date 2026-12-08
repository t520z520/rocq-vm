(** * Checked Sail halfword store faults one or three bytes past a configured CLINT word slot *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  HartStateEquiv PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses ScalarAccessPmaRangeComposition
  ScalarAccessBoardExactPmaClintWordOddOffsetLoadFault ScalarAccessBoardExactPmaClintWordOddOffsetStoreSource
  ScalarAccessExecuteStore ScalarAccessGeometry ScalarAccessMmioStoreWidth ScalarAccessWriteLoop
  ScalarAccessWriteAnnounce MemMisalignedMacro.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintWordOddOffsetStoreFault
  ScalarAccessBoardExactPmaClintHalfwordOddOffsetStoreSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_clint_halfword_odd_offset_checked_store_fault target plus_three (source : word64) cs priv tlb sys s :
  let pa := scalar_clint_word_odd_offset_addr target plus_three in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (forall i, 0 <= i < 2 -> pmp_check (csr_pmp cs) eff (bv_add_Z pa i) W1 AccStore = true) ->
  exists tea twrite,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 2 ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) 2 (scalar_store_payload W2 source) ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) twrite /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W2 (word_to_le_bytes W2 source)
      [scalar_clint_halfword_odd_offset_store_fault_txn target plus_three source] (StoreFault ExcStoreAccessFault pa [] tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_halfword_odd_offset_store_fault_txn target plus_three source] sys sys.
Proof.
  intros pa mem eff ps Hhart Hbare Hregions Hpmp Hlegal Hallow.
  pose proof (scalar_exact_board_clint_halfword_odd_offset_source_store_fault target plus_three source cs priv tlb sys
    Hbare Hallow) as Hsource.
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa 2
    ltac:(lia) Hregions ltac:(lia)) as (tpma & Hsail_pma).
  pose proof (scalar_clint_halfword_odd_offset_store_pma target plus_three) as Hpma.
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) 2 = false).
  { unfold pa, scalar_clint_word_odd_offset_addr. destruct plus_three, target as [|compare high];
      try (destruct compare, high); reflexivity. }
  change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa 2 AccStore false false =
    Some pma_mmio_attrs) in Hpma.
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Halign in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA ps (ST.Physaddr pa) 2 false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 2 0 ST.CanSplit = ST.returnM (2, 1)).
  { unfold pa, scalar_clint_word_odd_offset_addr. destruct plus_three, target as [|compare high];
      try (destruct compare, high); vm_compute; reflexivity. }
  change (Sail.split_misaligned (ST.Physaddr pa) 2
    (ST.Phys_Mem_Access_Info_granule_size_exp (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0))
    (ST.Phys_Mem_Access_Info_splittable (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0)) =
    ST.returnM (2, 1)) in Hsplit.
  assert (Hperm : forall addr, pmp_check (csr_pmp cs) eff addr W1 AccStore = true ->
    exists trace, sail_run handle (Sail.pmpCheck (ST.Physaddr addr) 1 (ST.Store ST.Data) ps)
      (s, mem) None (s, mem) trace).
  { intros addr Hallowed.
    destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
      addr 1 eff AccStore Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (trace & Hrun).
    change (sail_run handle (Sail.pmpCheck (ST.Physaddr addr) 1 (ST.Store ST.Data) ps)
      (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff addr W1 AccStore))
      (s, mem) trace) in Hrun.
    rewrite Hallowed in Hrun. now exists trace. }
  assert (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs physical]. reflexivity. }
  assert (Hchunks : forall i, 0 <= i < 2 ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * 1)) in
    exists tp tm,
      sail_run handle (Sail.pmpCheck addr 1 (ST.Store ST.Data) ps) (s, mem) None (s, mem) tp /\
      sail_run handle (Sail.within_mmio_writable addr 1) (s, mem) true (s, mem) tm).
  { intros i Hi addr. unfold addr. rewrite Z.mul_1_r, sail_scalar_address_offset.
    destruct (Hperm _ (Hallow i Hi)) as (tp & Hp).
    destruct (ScalarAccessBoardExactPmaClintWordOddOffsetStoreFault.scalar_clint_word_odd_offset_writable target plus_three i s mem ltac:(lia) Hhart) as (tm & Hm).
    exists tp, tm. exact (conj Hp Hm). }
  destruct (sail_scalar_mmio_announce_from_chunks handle Hnoextra 2 1 1 ps ST.PBMT_PMA
    pa (s, mem) (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0) _ Hpriority Hsplit Hchunks)
    as (tea & Hea).
  destruct (Hchunks 0 ltac:(lia)) as (tpl & tml & Hpl & Hml).
  cbv beta iota zeta in Hpl, Hml.
  rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero in Hpl, Hml.
  destruct (ScalarAccessBoardExactPmaClintWordOddOffsetStoreFault.scalar_clint_word_odd_offset_reject_write target plus_three s mem
    (@scalar_write_chunk 2 1 (scalar_store_payload W2 source) 0) Hhart) as (td & Hd).
  assert (Hvalue : exists trace, sail_run handle
    (Sail.checked_mem_write (ST.Physaddr pa) 2 (scalar_store_payload W2 source)
      (ST.Store ST.Data) ST.PBMT_PMA ps tt false false false)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace).
  { eexists. unfold Sail.checked_mem_write.
    eapply run_lift_then_catch; [exact Hnoextra | exact Hpriority |].
    cbn beta iota zeta. rewrite mr_bind_return.
    rewrite Hsplit, mr_lift_return, mr_bind_return.
    cbn beta iota zeta.
    cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.write_kind_of_flags].
    rewrite mr_lift_return, mr_bind_return. cbn beta iota zeta.
    unfold ST.Defs.untilMT. cbn [ST.Defs.untilMT' ST.Defs.Zwf_guarded].
    rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
    cbn [Sail.bits_of_physaddr]. change (0 * 1) with 0.
    rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
    eapply run_lift_then_catch3; [exact Hnoextra | exact Hpl |].
    cbn beta iota zeta. rewrite mr_seq_return.
    eapply run_lift_then_catch3; [exact Hnoextra | exact Hml |].
    cbn beta iota zeta.
    eapply ScalarAccessMmioStoreWidth.scalar_mmio_run_lift_then_catch4; [exact Hnoextra | exact Hd |].
    cbn beta iota zeta.
    cbn [ST.Defs.bind0 ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind].
    constructor.
  }
  destruct Hvalue as (twrite & Hwrite).
  exists tea, (twrite ++ []). split; [exact Hea|]. split; [|exact Hsource].
  unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
  eapply sail_run_bind; [exact Hwrite |]. cbn beta iota zeta. constructor.
Qed.

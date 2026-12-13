(** * Checked CLINT doubleword stores whose first byte or halfword is rejected *)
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
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaAddresses ScalarAccessPmaRangeComposition
  ScalarAccessBoardExactPmaClintWordMisalignedLoadData
  ScalarAccessBoardExactPmaClintW8SubwordLoadSource ScalarAccessBoardExactPmaClintW8SubwordStoreSource
  ScalarAccessBoardExactPmaClintWordOddOffsetStoreFault ScalarAccessExecuteStore ScalarAccessGeometry
  ScalarAccessMmioStoreWidth ScalarAccessWriteLoop MemMisalignedMacro.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Ltac destruct_route target upper offset :=
  destruct upper; destruct offset as [|plus_three]; try destruct plus_three;
  destruct target as [timer|]; try destruct timer.

Local Lemma scalar_clint_w8_subword_writable target upper offset i s mem :
  let pa := scalar_clint_w8_subword_load_addr target upper offset in
  let chunk := width_bytes_Z (scalar_clint_word_misaligned_chunk_width offset) in
  let addr := bv_add_Z pa (i * chunk) in
  0 <= i < scalar_clint_w8_subword_count offset ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists trace, sail_run handle (Sail.within_mmio_writable (ST.Physaddr addr) chunk)
    (s, mem) true (s, mem) trace.
Proof.
  intros pa chunk addr Hi Hhart.
  assert (Hpa : 0x02000000 <= bv_unsigned pa <= 0x02010000).
  { assert (Hspan : ((0x02000000 <=? bv_unsigned pa) && (bv_unsigned pa <=? 0x02010000)) = true).
    { unfold pa. destruct_route target upper offset; reflexivity. }
    apply Bool.andb_true_iff in Hspan as (Hlo & Hhi).
    apply Z.leb_le in Hlo, Hhi. now split. }
  assert (Hchunk : 1 <= chunk <= 2).
  { unfold chunk. destruct offset; cbv [scalar_clint_word_misaligned_chunk_width width_bytes_Z width_bytes]; lia. }
  assert (Hindex : 0 <= i < 8).
  { destruct offset; cbn [scalar_clint_w8_subword_count] in Hi; lia. }
  assert (Haddr : bv_unsigned addr = bv_unsigned pa + i * chunk).
  { unfold addr. rewrite bv_add_Z_unsigned, bv_wrap_small; [reflexivity|].
    unfold bv_modulus. nia. }
  assert (Hwithin : exists trace, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr addr) chunk) s true s trace).
  { unfold Sail.within_clint. change (negb Sail.plat_have_clint) with false.
    eexists. eapply SailRunNext; [reflexivity|]. cbn beta zeta. rewrite Hhart.
    assert (Hfirst : (0x02000000 <=? bv_unsigned addr) = true) by
      (apply Z.leb_le; rewrite Haddr; nia).
    assert (Hlast : (bv_unsigned addr + chunk <=? 0x020C0000) = true) by
      (apply Z.leb_le; rewrite Haddr; nia).
    rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_uint64.
    lazymatch goal with |- sail_run _ _ _ _ _ ?trace =>
      change (sail_run (with_registers reject_effects)
        (ST.returnM ((0x02000000 <=? bv_unsigned addr) && (bv_unsigned addr + chunk <=? 0x020C0000)))
        s true s trace)
    end.
    rewrite Hfirst, Hlast. constructor. }
  destruct Hwithin as (trace & Hwithin).
  exists (trace ++ []). unfold Sail.within_mmio_writable. cbn [Sail.get_config_rvfi].
  unfold ST.Defs.or_boolM at 1.
  eapply sail_run_bind; [eapply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical; exact Hwithin|].
  cbn beta iota zeta. constructor.
Qed.

Local Lemma scalar_clint_w8_subword_reject_write target upper offset s mem :
  let pa := ST.Physaddr (scalar_clint_w8_subword_load_addr target upper offset) in
  let chunk := width_bytes_Z (scalar_clint_word_misaligned_chunk_width offset) in
  forall data : mword (8 * chunk),
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
    exists trace, sail_run handle (Sail.mmio_write pa chunk data)
      (s, mem) (Values.Err (pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace.
Proof.
  intros pa chunk data Hhart.
  assert (Hwithin : exists trace, sail_run (with_registers reject_effects)
    (Sail.within_clint pa chunk) s true s trace).
  { unfold Sail.within_clint. change (negb Sail.plat_have_clint) with false.
    eexists. eapply SailRunNext; [reflexivity|]. cbn beta zeta. rewrite Hhart.
    unfold pa, chunk, scalar_clint_w8_subword_load_addr.
    destruct_route target upper offset; constructor. }
  destruct Hwithin as (twithin & Hwithin).
  assert (Hwrite : exists trace, sail_run (with_registers reject_effects)
    (Sail.mmio_write pa chunk data) s (Values.Err (pa, ST.E_SAMO_Access_Fault tt)) s trace).
  { eexists. unfold Sail.mmio_write. eapply sail_run_bind; [exact Hwithin|].
    cbn beta iota. unfold Sail.clint_store.
    do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
    unfold pa, chunk, scalar_clint_w8_subword_load_addr.
    destruct_route target upper offset; constructor. }
  destruct Hwrite as (trace & Hwrite). exists trace.
  now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.

Local Lemma scalar_clint_w8_subword_checked_store_stops target upper offset sys s priv info
    tpma tpmp tmmio tread (data : mword (8 * 8)) :
  let pa := ST.Physaddr (scalar_clint_w8_subword_load_addr target upper offset) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let chunk := width_bytes_Z (scalar_clint_word_misaligned_chunk_width offset) in
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA priv pa 8 false)
    (s, mem) (Values.Ok info) (s, mem) tpma ->
  Sail.split_misaligned pa 8 (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) =
    ST.returnM (scalar_clint_w8_subword_count offset, chunk) ->
  sail_run handle (Sail.pmpCheck pa chunk (ST.Store ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run handle (Sail.within_mmio_writable pa chunk) (s, mem) true (s, mem) tmmio ->
  sail_run handle (Sail.mmio_write pa chunk (@scalar_write_chunk 8 chunk data 0))
    (s, mem) (Values.Err (pa, ST.E_SAMO_Access_Fault tt)) (s, mem) tread ->
  exists trace, sail_run handle
    (Sail.checked_mem_write pa 8 data (ST.Store ST.Data) ST.PBMT_PMA priv tt false false false)
    (s, mem) (Values.Err (pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace.
Proof.
  intros pa mem chunk Hpma Hsplit Hpmp Hmmio Hwrite.
  destruct offset; cbn [scalar_clint_w8_subword_count] in Hsplit.
  all: eexists; unfold Sail.checked_mem_write.
  all: eapply run_lift_then_catch; [intros T e [regs physical]; reflexivity | exact Hpma |].
  all: cbn beta iota zeta; rewrite mr_bind_return.
  all: rewrite Hsplit, mr_lift_return, mr_bind_return.
  all: cbn beta iota zeta.
  all: cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.write_kind_of_flags].
  all: rewrite mr_lift_return, mr_bind_return; cbn beta iota zeta.
  all: unfold ST.Defs.untilMT; cbn [ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  all: rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
  all: cbn [Sail.bits_of_physaddr]; change (0 * chunk) with 0.
  all: rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
  all: eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hpmp |].
  all: cbn beta iota zeta; rewrite mr_seq_return.
  all: eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hmmio |].
  all: cbn beta iota zeta.
  all: eapply ScalarAccessMmioStoreWidth.scalar_mmio_run_lift_then_catch4;
    [intros T e [regs physical]; reflexivity | exact Hwrite |].
  all: cbn beta iota zeta.
  all: cbn [ST.Defs.bind0 ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind].
  all: constructor.
Qed.

Theorem scalar_exact_board_clint_w8_subword_checked_store_fault target upper offset
    (source : word64) cs priv tlb sys s :
  let pa := scalar_clint_w8_subword_load_addr target upper offset in
  let txn := scalar_clint_w8_subword_store_fault_txn target upper offset source in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_clint_w8_subword_store_pmp_allowed cs eff pa offset ->
  exists tea twrite,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 8 ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) 8 (scalar_store_payload W8 source) ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) twrite /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8 (word_to_le_bytes W8 source)
      [txn] (StoreFault ExcStoreAccessFault pa [] tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys.
Proof.
  intros pa txn mem eff ps Hhart Hbare Hregions Hpmp Hlegal Hallow.
  pose proof (scalar_exact_board_clint_w8_subword_source_store_fault target upper offset source cs priv tlb sys
    Hbare Hallow) as Hsource.
  set (w := scalar_clint_word_misaligned_chunk_width offset).
  set (chunk := width_bytes_Z w).
  set (count := scalar_clint_w8_subword_count offset).
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa 8
    ltac:(lia) Hregions ltac:(lia)) as (tpma & Hsail_pma).
  pose proof (scalar_clint_w8_subword_store_pma target upper offset) as Hpma.
  change (pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa 8 AccStore false false = Some pma_mmio_attrs) in Hpma.
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) 8 = false).
  { unfold pa. destruct_route target upper offset; reflexivity. }
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Halign in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA ps (ST.Physaddr pa) 8 false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 8 0 ST.CanSplit =
    ST.returnM (count, chunk)).
  { unfold pa, count, chunk, w. destruct_route target upper offset; vm_compute; reflexivity. }
  assert (Hbounded : 0 <= chunk < bv_modulus 64).
  { unfold chunk, w, bv_modulus. destruct offset; cbv [scalar_clint_word_misaligned_chunk_width width_bytes_Z width_bytes]; lia. }
  assert (Hperm : forall addr, pmp_check (csr_pmp cs) eff addr w AccStore = true ->
    exists trace, sail_run handle (Sail.pmpCheck (ST.Physaddr addr) chunk (ST.Store ST.Data) ps)
      (s, mem) None (s, mem) trace).
  { intros addr Hallowed.
    destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
      addr chunk eff AccStore Hpmp Hlegal Hbounded) as (trace & Hrun).
    change (sail_run handle (Sail.pmpCheck (ST.Physaddr addr) chunk (ST.Store ST.Data) ps)
      (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff addr w AccStore))
      (s, mem) trace) in Hrun.
    rewrite Hallowed in Hrun. now exists trace. }
  assert (Hchunks : forall i, 0 <= i < count ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * chunk)) in
    exists tp tm,
      sail_run handle (Sail.pmpCheck addr chunk (ST.Store ST.Data) ps) (s, mem) None (s, mem) tp /\
      sail_run handle (Sail.within_mmio_writable addr chunk) (s, mem) true (s, mem) tm).
  { intros i Hi addr. unfold addr. rewrite sail_scalar_address_offset.
    destruct (Hperm _ (Hallow i Hi)) as (tp & Hp).
    destruct (scalar_clint_w8_subword_writable target upper offset i s mem Hi Hhart) as (tm & Hm).
    exists tp, tm. exact (conj Hp Hm). }
  assert (Hannounce : exists trace,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 8 ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) trace).
  { destruct offset.
    - eapply (sail_scalar_mmio_announce_from_chunks handle ltac:(intros T e [regs physical]; reflexivity)
        8 3 chunk ps ST.PBMT_PMA pa (s, mem) _ _ Hpriority Hsplit Hchunks).
    - eapply (sail_scalar_mmio_announce_from_chunks handle ltac:(intros T e [regs physical]; reflexivity)
        8 7 chunk ps ST.PBMT_PMA pa (s, mem) _ _ Hpriority Hsplit Hchunks). }
  destruct Hannounce as (tea & Hea).
  assert (Hcount : 0 <= 0 < count) by (unfold count; destruct offset; cbv [scalar_clint_w8_subword_count]; lia).
  destruct (Hchunks 0 Hcount) as (tpl & tml & Hpl & Hml).
  cbv beta iota zeta in Hpl, Hml.
  change (0 * chunk) with 0 in Hpl, Hml.
  rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero in Hpl, Hml.
  destruct (scalar_clint_w8_subword_reject_write target upper offset s mem
    (@scalar_write_chunk 8 chunk (scalar_store_payload W8 source) 0) Hhart) as (td & Hd).
  destruct (scalar_clint_w8_subword_checked_store_stops target upper offset sys s ps _
    _ tpl tml td (scalar_store_payload W8 source) Hpriority Hsplit Hpl Hml Hd) as (twrite & Hwrite).
  exists tea, (twrite ++ []). split; [exact Hea|]. split; [|exact Hsource].
  unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
  eapply sail_run_bind; [exact Hwrite |]. cbn beta iota zeta. constructor.
Qed.

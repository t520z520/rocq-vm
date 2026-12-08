(** * Generated odd-address halfword MMIO denial across the full CLINT window *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  HartStateEquiv PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardExactPmaClintNarrowCheckedRead
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses ScalarAccessPmaRangeComposition
  ScalarAccessExecuteStore ScalarAccessGeometry ScalarAccessMmioStoreWidth ScalarAccessWriteLoop
  ScalarAccessWriteAnnounce MemMisalignedMacro
  ScalarAccessBoardExactPmaClintWordOddOffsetStoreFault
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNarrowWindowPhysical
  ScalarAccessBoardExactPmaClintOddHalfwordWindowSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma scalar_clint_odd_halfword_byte pa i :
  scalar_clint_window_odd_halfword_access pa -> 0 <= i < 2 ->
  scalar_clint_window (bv_add_Z pa i) 1.
Proof.
  intros [[Hlo Hhi] _] Hi.
  unfold scalar_clint_window. rewrite bv_add_Z_unsigned, bv_wrap_small
    by (change (0 <= bv_unsigned pa + i < 18446744073709551616); lia).
  lia.
Qed.

Local Lemma scalar_clint_odd_halfword_first_byte pa :
  scalar_clint_window_odd_halfword_access pa -> scalar_clint_window pa 1.
Proof. intros [[Hlo Hhi] _]; split; lia. Qed.

Local Lemma scalar_clint_odd_halfword_sail_alignment pa :
  scalar_clint_window_odd_halfword_access pa ->
  Sail.is_aligned_paddr (ST.Physaddr pa) 2 = false.
Proof.
  intros [_ Hodd]. unfold Sail.is_aligned_paddr.
  now rewrite ScalarAccessGeometry.scalar_uint64, Hodd.
Qed.

Local Lemma scalar_clint_odd_halfword_sail_split pa :
  scalar_clint_window_odd_halfword_access pa ->
  Sail.split_misaligned (ST.Physaddr pa) 2 0 ST.CanSplit = ST.returnM (2, 1).
Proof.
  intros [_ Hodd].
  rewrite sail_scalar_uniform_split by lia.
  unfold sail_scalar_uniform_width, ScalarAccessGeometry.scalar_largest_common_pow2.
  rewrite <- Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pa); lia).
  rewrite Hodd.
  change (2 mod 8 =? 0) with false. change (2 mod 4 =? 0) with false.
  now rewrite !Bool.andb_false_r.
Qed.

Local Lemma scalar_clint_odd_halfword_reject_write pa (payload : mword 8) sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  scalar_clint_window pa 1 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists trace, sail_run handle (Sail.mmio_write (ST.Physaddr pa) 1 payload)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace.
Proof.
  intros mem Hrange Hhart.
  destruct (scalar_clint_window_within pa 1 s Hrange Hhart) as (twithin & Hwithin).
  assert (Hdevice : exists trace, sail_run (with_registers reject_effects)
    (Sail.mmio_write (ST.Physaddr pa) 1 payload)
    s (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) s trace).
  { eexists. unfold Sail.mmio_write. eapply sail_run_bind; [exact Hwithin|].
    cbn beta iota. unfold Sail.clint_store.
    do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
    unfold Sail.__id.
    change (1 =? 4) with false. change (1 =? 8) with false.
    change (false || false) with false.
    rewrite !Bool.andb_false_r. constructor. }
  destruct Hdevice as (trace & Hdevice). exists trace.
  now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.

(** The later byte requests are never reached. Their PMP decisions do not
    occur as premises of this checked execution. *)
Local Lemma scalar_clint_odd_halfword_window_checked_first_fault addr sys s priv info tpma tpmp tmmio tread :
  let pa := ST.Physaddr (addr) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv pa 2 false)
    (s, mem) (Values.Ok info) (s, mem) tpma ->
  Sail.split_misaligned pa 2 (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (2, 1) ->
  sail_run handle (Sail.pmpCheck pa 1 (ST.Load ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run handle (Sail.within_mmio_readable pa 1) (s, mem) true (s, mem) tmmio ->
  sail_run handle (Sail.mmio_read (ST.Load ST.Data) pa 1)
    (s, mem) (Values.Err (pa, ST.E_Load_Access_Fault tt)) (s, mem) tread ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.Load ST.Data) ST.PBMT_PMA priv pa 2 false false false false)
    (s, mem) (Values.Err (pa, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros pa mem Hpma Hsplit Hpmp Hmmio Hread.
  eexists. unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [intros T e [regs physical]; reflexivity | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_assert_true, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr]. change (0 * 1) with 0.
  rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
  eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hpmp |].
  cbn beta iota zeta. rewrite mr_seq_return.
  eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hmmio |].
  cbn beta iota zeta.
  eapply ScalarAccessBoardClintCheckedRead.scalar_clint_run_lift_then_catch4;
    [intros T e [regs physical]; reflexivity | exact Hread | constructor].
Qed.

Theorem scalar_exact_board_clint_window_odd_halfword_checked_load_fault pa cs priv tlb sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  scalar_clint_window_odd_halfword_access pa ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W1 AccLoad = true ->
  exists trace,
    sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) 2 false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa W2
      [scalar_clint_window_load_fault_txn pa W1] (LoadFault ExcLoadAccessFault pa tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_window_load_fault_txn pa W1] sys sys.
Proof.
  intros mem eff Hscope Hhart Hbare Hregions Hpmp Hlegal Hallow.
  pose proof (scalar_clint_odd_halfword_first_byte pa Hscope) as Hbyte.
  destruct (scalar_clint_narrow_window_mmio_load pa W1 sys s
    (or_introl eq_refl) Hbyte Hhart) as (tread & Hread).
  destruct (ScalarAccessBoardExactPmaClintNarrowWindowPhysical.scalar_clint_narrow_window_mmio_flag
    false pa W1 s mem Hbyte Hhart) as (tmmio & Hmmio).
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s false pa 2
    ltac:(lia) Hregions ltac:(lia)) as (tpma & Hsail_pma).
  assert (Hpma : pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa 2 AccLoad false false = Some pma_mmio_attrs).
  { apply scalar_clint_window_pma; [lia|exact (proj1 Hscope)|tauto]. }
  pose proof (scalar_clint_odd_halfword_sail_alignment pa Hscope) as Haligned_sail.
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Haligned_sail in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) 2 false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa 1 eff AccLoad Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (tpmp & Hpmp_run).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 1 (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) eff pa W1 AccLoad))
    (s, mem) tpmp) in Hpmp_run.
  rewrite Hallow in Hpmp_run.
  pose proof (scalar_clint_odd_halfword_sail_split pa Hscope) as Hsplit.
  destruct (scalar_clint_odd_halfword_window_checked_first_fault pa sys s (pmp_sail_priv eff)
    _ _ tpmp tmmio tread Hpriority Hsplit Hpmp_run Hmmio Hread) as (trace & Hchecked).
  exists trace. split.
  - now apply sail_mem_read_clint_from_checked_fault.
  - now apply scalar_exact_board_clint_window_odd_halfword_source_load_fault.
Qed.

Theorem scalar_exact_board_clint_window_odd_halfword_checked_store_fault pa (source : word64) cs priv tlb sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  scalar_clint_window_odd_halfword_access pa ->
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
      [scalar_clint_window_store_fault_txn pa W1 source] (StoreFault ExcStoreAccessFault pa [] tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_window_store_fault_txn pa W1 source] sys sys.
Proof.
  intros mem eff ps Hscope Hhart Hbare Hregions Hpmp Hlegal Hallow.
  assert (Hlo : pmp_check (csr_pmp cs) eff pa W1 AccStore = true).
  { specialize (Hallow 0 ltac:(lia)).
    now rewrite <- sail_scalar_address_offset, ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero in Hallow. }
  pose proof (scalar_exact_board_clint_window_odd_halfword_source_store_fault pa source cs priv tlb sys
    Hscope Hbare Hlo (Hallow 1 ltac:(lia))) as Hsource.
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa 2
    ltac:(lia) Hregions ltac:(lia)) as (tpma & Hsail_pma).
  assert (Hpma : pma_check_range cfg pa 2 AccStore false false = Some pma_mmio_attrs).
  { apply scalar_clint_window_pma; [lia|exact (proj1 Hscope)|tauto]. }
  pose proof (scalar_clint_odd_halfword_sail_alignment pa Hscope) as Halign.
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
  pose proof (scalar_clint_odd_halfword_sail_split pa Hscope) as Hsplit.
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
    destruct (ScalarAccessBoardExactPmaClintNarrowWindowPhysical.scalar_clint_narrow_window_mmio_flag
      true (bv_add_Z pa i) W1 s mem (scalar_clint_odd_halfword_byte pa i Hscope Hi) Hhart) as (tm & Hm).
    exists tp, tm. exact (conj Hp Hm). }
  destruct (sail_scalar_mmio_announce_from_chunks handle Hnoextra 2 1 1 ps ST.PBMT_PMA
    pa (s, mem) (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0) _ Hpriority Hsplit Hchunks)
    as (tea & Hea).
  destruct (Hchunks 0 ltac:(lia)) as (tpl & tml & Hpl & Hml).
  cbv beta iota zeta in Hpl, Hml.
  rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero in Hpl, Hml.
  destruct (scalar_clint_odd_halfword_reject_write pa
    (@scalar_write_chunk 2 1 (scalar_store_payload W2 source) 0) sys s
    (scalar_clint_odd_halfword_first_byte pa Hscope) Hhart) as (td & Hd).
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

(** * Generated CLINT access faults at the first W4 fragment of a split W8 *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed SailEarlyReturn
  HartStateEquiv PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardExactPmaClintNarrowCheckedRead
  ScalarAccessBoardExactPma ScalarAccessPmaRangeComposition
  ScalarAccessExecuteStore ScalarAccessGeometry ScalarAccessSourceGeometry ScalarAccessWriteLoop ScalarAccessWriteAnnounce
  ScalarAccessBoardExactPmaClintWordOddOffsetStoreFault
  ScalarAccessBoardClintWordWindowRoute ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintNarrowWindowPhysical
  ScalarAccessBoardExactPmaClintSplitWindowSource ScalarAccessBoardExactPmaClintSplitWindowPhysical
  ScalarAccessBoardExactPmaClintW8FirstWordFaultSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition split_info := ST.Build_Phys_Mem_Access_Info ST.CanSplit 0.

Local Lemma scalar_clint_w4_rejected_offset pa off :
  scalar_clint_window pa 4 ->
  ~ scalar_clint_word_register_offset (bv_unsigned pa - 0x02000000) ->
  scalar_clint_word_register_offset off ->
  0 <= off < 2 ^ 64 ->
  eq_vec (@sub_vec 64 pa Sail.plat_clint_base) (Z_to_bv 64 off) = false.
Proof.
  intros [Hlo Hhi] Hreject Hregister Hoffset.
  apply eq_vec_false_iff. intro Heq. apply (f_equal bv_unsigned) in Heq.
  unfold Operators_mwords.sub_vec, Operators_mwords.word_binop, MachineWord.sub in Heq.
  change Sail.plat_clint_base with (Z_to_bv 64 0x02000000) in Heq.
  rewrite bv_sub_unsigned in Heq.
  change (bv_unsigned (Z_to_bv 64 0x02000000)) with 0x02000000 in Heq.
  rewrite bv_wrap_small in Heq by (change
    (0 <= bv_unsigned pa - 0x02000000 < 18446744073709551616); lia).
  rewrite Z_to_bv_unsigned, bv_wrap_small in Heq by exact Hoffset.
  exact (Hreject (eq_ind_r scalar_clint_word_register_offset Hregister Heq)).
Qed.

Local Ltac reject_clint_word pa Hrange Hreject literal :=
  let H := fresh "Hoffset" in
  assert (H : eq_vec (@sub_vec 64 pa Sail.plat_clint_base) (Z_to_bv 64 literal) = false)
    by (eapply scalar_clint_w4_rejected_offset; [exact Hrange | exact Hreject |
      unfold scalar_clint_word_register_offset; auto 6 |
      change (0 <= literal < 18446744073709551616); lia]);
  rewrite H.

Local Ltac reject_clint_word_decoder pa Hrange Hreject :=
  change (@add_vec 64 Sail.MSIP_BASE (@Sail.zero_extend' 64 64 (@shiftl 64 (Z_to_bv 64 0) 2)))
    with (Z_to_bv 64 0);
  change (@add_vec 64 Sail.MTIMECMP_BASE (@Sail.zero_extend' 64 64 (@shiftl 64 (Z_to_bv 64 0) 3)))
    with (Z_to_bv 64 0x4000);
  change (@add_vec 64 Sail.MTIMECMP_BASE_HI (@Sail.zero_extend' 64 64 (@shiftl 64 (Z_to_bv 64 0) 3)))
    with (Z_to_bv 64 0x4004);
  change Sail.MTIME_BASE with (Z_to_bv 64 0xBFF8);
  change Sail.MTIME_BASE_HI with (Z_to_bv 64 0xBFFC);
  reject_clint_word pa Hrange Hreject 0;
  reject_clint_word pa Hrange Hreject 0x4000;
  reject_clint_word pa Hrange Hreject 0x4004;
  reject_clint_word pa Hrange Hreject 0xBFF8;
  reject_clint_word pa Hrange Hreject 0xBFFC.

Lemma scalar_clint_w4_rejected_mmio pa (payload : word32) s mem :
  scalar_clint_window pa 4 ->
  ~ scalar_clint_word_register_offset (bv_unsigned pa - 0x02000000) ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  (exists trace, sail_run handle (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr pa) 4)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace) /\
  (exists trace, sail_run handle (Sail.mmio_write (ST.Physaddr pa) 4 payload)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace).
Proof.
  intros Hrange Hreject Hhart.
  destruct (scalar_clint_window_within pa 4 s Hrange Hhart) as (twithin & Hwithin).
  split.
  - assert (Hdevice : exists trace, sail_run (with_registers reject_effects)
      (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr pa) 4)
      s (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) s trace).
    { eexists. unfold Sail.mmio_read. eapply sail_run_bind; [exact Hwithin|].
      cbn beta iota. unfold Sail.clint_load.
      do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
      reject_clint_word_decoder pa Hrange Hreject. constructor. }
    destruct Hdevice as (trace & Hdevice). exists trace.
    now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - assert (Hdevice : exists trace, sail_run (with_registers reject_effects)
      (Sail.mmio_write (ST.Physaddr pa) 4 payload)
      s (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) s trace).
    { eexists. unfold Sail.mmio_write. eapply sail_run_bind; [exact Hwithin|].
      cbn beta iota. unfold Sail.clint_store.
      do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
      reject_clint_word_decoder pa Hrange Hreject. constructor. }
    destruct Hdevice as (trace & Hdevice). exists trace.
    now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.

Local Lemma scalar_clint_w8_word_split_shape pa :
  scalar_uniform_width pa 8%nat = W4 ->
  Sail.split_misaligned (ST.Physaddr pa) 8
    (ST.Phys_Mem_Access_Info_granule_size_exp split_info)
    (ST.Phys_Mem_Access_Info_splittable split_info) = ST.returnM (2, 4).
Proof.
  intro Hwidth.
  pose proof (sail_scalar_native_width_agrees pa (width_bytes W8)
    ltac:(cbv [width_bytes]; lia) (scalar_clint_window_split_native pa W8)) as Hsplit.
  change (Sail.split_misaligned (ST.Physaddr pa) 8 0 ST.CanSplit =
    ST.returnM (Z.of_nat (8 / width_bytes (scalar_uniform_width pa 8%nat))%nat,
      width_bytes_Z (scalar_uniform_width pa 8%nat))) in Hsplit.
  rewrite Hwidth in Hsplit. exact Hsplit.
Qed.

Local Lemma scalar_clint_w8_word_pmp cs eff acc sys s addr :
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff addr W4 acc = true ->
  exists trace, sail_run handle
    (Sail.pmpCheck (ST.Physaddr addr) 4 (pmp_sail_access acc) (pmp_sail_priv eff))
    (s, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) None
    (s, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) trace.
Proof.
  intros Hpmp Hlegal Hallow.
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    addr 4 eff acc Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (trace & Hrun).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr addr) 4 (pmp_sail_access acc)
    (pmp_sail_priv eff)) (s, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
    (scalar_pmp_result acc (pmp_check (csr_pmp cs) eff addr W4 acc))
    (s, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) trace) in Hrun.
  rewrite Hallow in Hrun. now exists trace.
Qed.

Theorem scalar_exact_board_clint_w8_first_word_checked_load_fault pa cs priv tlb sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  scalar_clint_w8_first_word_fault pa ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  exists trace,
    sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) 8 false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8
      [scalar_clint_window_load_fault_txn pa W4] (LoadFault ExcLoadAccessFault pa tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_window_load_fault_txn pa W4] sys sys.
Proof.
  intros mem eff Hscope Hhart Hbare Hregions Hpmp Hlegal Hallow.
  pose proof Hscope as (Hrange & Halign & Hwidth & Hreject).
  assert (Hfirst : scalar_clint_window pa 4)
    by (unfold scalar_clint_window in *; lia).
  destruct (scalar_clint_w4_rejected_mmio pa (Z_to_bv 32 0) s mem Hfirst Hreject Hhart)
    as ((tread & Hread) & _).
  destruct (ScalarAccessBoardExactPmaClintNarrowWindowPhysical.scalar_clint_narrow_window_mmio_flag
    false pa W4 s mem Hfirst Hhart) as (tmmio & Hmmio).
  destruct (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_sail_pma
    pa W8 false (pmp_sail_priv eff) s mem Hrange Halign Hregions) as (tpma & Hpma).
  destruct (scalar_clint_w8_word_pmp cs eff AccLoad sys s pa Hpmp Hlegal Hallow)
    as (tpmp & Hpmp_run).
  destruct (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_checked_first_read
    pa sys s (pmp_sail_priv eff) 8 2 4 tpma tpmp tmmio tread
    ltac:(tauto) Hpma (scalar_clint_w8_word_split_shape pa Hwidth) Hpmp_run Hmmio Hread)
    as (trace & Hchecked).
  exists trace. split.
  - now apply sail_mem_read_clint_from_checked_fault.
  - now apply scalar_exact_board_clint_w8_first_word_source_load_fault.
Qed.

Theorem scalar_exact_board_clint_w8_first_word_checked_store_fault pa source cs priv tlb sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  scalar_clint_w8_first_word_fault pa ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = true ->
  exists tea twrite,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 8 ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) 8 (scalar_store_payload W8 source) ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) twrite /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8 (word_to_le_bytes W8 source)
      [scalar_clint_window_store_fault_txn pa W4 source] (StoreFault ExcStoreAccessFault pa [] tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_window_store_fault_txn pa W4 source] sys sys.
Proof.
  intros mem eff ps Hscope Hhart Hbare Hregions Hpmp Hlegal Hfirst Hsecond.
  pose proof Hscope as (Hrange & Halign & Hwidth & Hreject).
  pose proof (scalar_exact_board_clint_w8_first_word_source_store_fault pa source cs priv tlb sys
    Hscope Hbare Hfirst Hsecond) as Hsource.
  assert (Hrange0 : scalar_clint_window pa 4)
    by (unfold scalar_clint_window in *; lia).
  assert (Hrange1 : scalar_clint_window (bv_add_Z pa 4) 4).
  { unfold scalar_clint_window in *. rewrite bv_add_Z_unsigned, bv_wrap_small;
      [lia | change (0 <= bv_unsigned pa + 4 < 18446744073709551616); lia]. }
  destruct (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_sail_pma
    pa W8 true ps s mem Hrange Halign Hregions) as (tpma & Hpma).
  pose proof (scalar_clint_w8_word_split_shape pa Hwidth) as Hsplit.
  destruct (scalar_clint_w8_word_pmp cs eff AccStore sys s pa Hpmp Hlegal Hfirst) as (tp0 & Hperm0).
  destruct (scalar_clint_w8_word_pmp cs eff AccStore sys s (bv_add_Z pa 4) Hpmp Hlegal Hsecond)
    as (tp1 & Hperm1).
  destruct (ScalarAccessBoardExactPmaClintNarrowWindowPhysical.scalar_clint_narrow_window_mmio_flag
    true pa W4 s mem Hrange0 Hhart) as (tm0 & Hmmio0).
  destruct (ScalarAccessBoardExactPmaClintNarrowWindowPhysical.scalar_clint_narrow_window_mmio_flag
    true (bv_add_Z pa 4) W4 s mem Hrange1 Hhart) as (tm1 & Hmmio1).
  assert (Hchunks : forall i, 0 <= i < 2 ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * 4)) in
    exists tp tm,
      sail_run handle (Sail.pmpCheck addr 4 (ST.Store ST.Data) ps) (s, mem) None (s, mem) tp /\
      sail_run handle (Sail.within_mmio_writable addr 4) (s, mem) true (s, mem) tm).
  { intros i Hi addr. unfold addr.
    assert (i = 0 \/ i = 1) as [-> | ->] by lia.
    - change (0 * 4) with 0. rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
      exists tp0, tm0. exact (conj Hperm0 Hmmio0).
    - change (1 * 4) with 4. rewrite sail_scalar_address_offset.
      exists tp1, tm1. exact (conj Hperm1 Hmmio1). }
  assert (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs physical]. reflexivity. }
  destruct (sail_scalar_mmio_announce_from_chunks handle Hnoextra 8 1 4
    ps ST.PBMT_PMA pa (s, mem) split_info tpma Hpma Hsplit Hchunks) as (tea & Hea).
  destruct (scalar_clint_w4_rejected_mmio pa (@scalar_write_chunk 8 4 (scalar_store_payload W8 source) 0)
    s mem Hrange0 Hreject Hhart) as (_ & td & Hdata).
  destruct (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_checked_first_write
    pa sys s ps 8 2 4 (scalar_store_payload W8 source) tpma tp0 tm0 td
    ltac:(tauto) Hpma Hsplit Hperm0 Hmmio0 Hdata) as (twrite & Hwrite).
  exists tea, (twrite ++ []). split; [exact Hea|]. split.
  - unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
    eapply sail_run_bind; [exact Hwrite|]. cbn beta iota zeta. constructor.
  - exact Hsource.
Qed.

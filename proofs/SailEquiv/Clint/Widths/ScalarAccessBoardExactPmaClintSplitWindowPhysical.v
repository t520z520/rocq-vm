(** * Generated CLINT denial at the first byte or halfword of a split access *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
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
  ScalarAccessExecuteStore ScalarAccessGeometry ScalarAccessSourceGeometry
  ScalarAccessMmioStoreWidth ScalarAccessWriteLoop ScalarAccessWriteAnnounce MemMisalignedMacro
  ScalarAccessBoardExactPmaClintWordOddOffsetStoreFault
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNarrowWindowPhysical
  ScalarAccessBoardExactPmaClintSplitWindowSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition split_info := ST.Build_Phys_Mem_Access_Info ST.CanSplit 0.

Local Lemma scalar_clint_split_width_range w : 0 < width_bytes_Z w <= 8.
Proof. destruct w; cbv [width_bytes_Z width_bytes]; lia. Qed.

Local Lemma scalar_clint_split_sail_alignment pa w :
  is_aligned pa w = false ->
  Sail.is_aligned_paddr (ST.Physaddr pa) (width_bytes_Z w) = false.
Proof.
  unfold is_aligned. intro Halign. apply bool_decide_eq_false_1 in Halign.
  unfold Sail.is_aligned_paddr. rewrite ScalarAccessGeometry.scalar_uint64, Z.rem_mod_nonneg.
  - now apply Z.eqb_neq.
  - pose proof (bv_unsigned_in_range 64 pa). lia.
  - pose proof (scalar_clint_split_width_range w). lia.
Qed.

Local Lemma scalar_clint_split_sail_shape pa w chunk :
  scalar_clint_window_narrow_split pa w chunk ->
  Sail.split_misaligned (ST.Physaddr pa) (width_bytes_Z w)
    (ST.Phys_Mem_Access_Info_granule_size_exp split_info)
    (ST.Phys_Mem_Access_Info_splittable split_info) =
    ST.returnM (Z.of_nat (scalar_clint_window_split_count w chunk), width_bytes_Z chunk).
Proof.
  intros (_ & _ & _ & _ & Hwidth).
  pose proof (sail_scalar_native_width_agrees pa (width_bytes w)
    ltac:(destruct w; cbv [width_bytes]; lia) (scalar_clint_window_split_native pa w)) as Hsplit.
  cbv zeta in Hsplit. now rewrite Hwidth in Hsplit.
Qed.

Local Lemma scalar_clint_split_counts pa w chunk :
  scalar_clint_window_narrow_split pa w chunk ->
  let count := Z.of_nat (scalar_clint_window_split_count w chunk) in
  count = 1 \/ count = 2 \/ count = 4 \/ count = 8.
Proof.
  intros ([-> | [-> | ->]] & [-> | ->] & _); vm_compute; lia.
Qed.

Local Lemma scalar_clint_split_sail_pma pa w (store : bool) priv s mem :
  let access := if store then ST.Store ST.Data else ST.Load ST.Data in
  scalar_clint_window pa (width_bytes_Z w) ->
  is_aligned pa w = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  exists trace, sail_run handle
    (Sail.check_pma_with_pmp_priority access ST.PBMT_PMA priv (ST.Physaddr pa) (width_bytes_Z w) false)
    (s, mem) (Values.Ok split_info) (s, mem) trace.
Proof.
  intros access Hrange Halign Hregions.
  pose proof (scalar_clint_split_width_range w) as Hsize.
  pose proof (scalar_clint_split_sail_alignment pa w Halign) as Hsail_align.
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s store pa (width_bytes_Z w)
    ltac:(lia) Hregions Hsize) as (tpma & Hsail).
  assert (Hpma : pma_check_range cfg pa (width_bytes_Z w) (if store then AccStore else AccLoad)
    false false = Some pma_mmio_attrs).
  { apply scalar_clint_window_pma; [lia|exact Hrange|destruct store; tauto]. }
  change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa (width_bytes_Z w) (if store then AccStore else AccLoad) false false = Some pma_mmio_attrs) in Hpma.
  cbv beta iota zeta in Hsail. rewrite Hpma, Hsail_align in Hsail.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail) as Hphysical.
  exists (tpma ++ []). unfold Sail.check_pma_with_pmp_priority.
  eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hphysical|constructor].
Qed.

Local Lemma scalar_clint_split_mmio_reject_write pa chunk
    (payload : mword (8 * width_bytes_Z chunk)) sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  chunk = W1 \/ chunk = W2 ->
  scalar_clint_window pa (width_bytes_Z chunk) ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists trace, sail_run handle (Sail.mmio_write (ST.Physaddr pa) (width_bytes_Z chunk) payload)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace.
Proof.
  intros mem Hchunk Hrange Hhart.
  destruct (scalar_clint_window_within pa (width_bytes_Z chunk) s Hrange Hhart)
    as (twithin & Hwithin).
  assert (Hdevice : exists trace, sail_run (with_registers reject_effects)
    (Sail.mmio_write (ST.Physaddr pa) (width_bytes_Z chunk) payload)
    s (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) s trace).
  { eexists. unfold Sail.mmio_write. eapply sail_run_bind; [exact Hwithin|].
    cbn beta iota. unfold Sail.clint_store.
    do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
    destruct Hchunk as [-> | ->];
      change (width_bytes_Z W1) with 1; change (width_bytes_Z W2) with 2;
      unfold Sail.__id;
      change (1 =? 4) with false; change (1 =? 8) with false;
      change (2 =? 4) with false; change (2 =? 8) with false;
      change (false || false) with false;
      rewrite !Bool.andb_false_r; constructor. }
  destruct Hdevice as (trace & Hdevice). exists trace.
  now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.

Local Lemma scalar_clint_split_checked_first_read addr sys s priv width count chunk tpma tpmp tmmio tread :
  let pa := ST.Physaddr addr in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  count = 1 \/ count = 2 \/ count = 4 \/ count = 8 ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv pa width false)
    (s, mem) (Values.Ok split_info) (s, mem) tpma ->
  Sail.split_misaligned pa width (ST.Phys_Mem_Access_Info_granule_size_exp split_info)
    (ST.Phys_Mem_Access_Info_splittable split_info) = ST.returnM (count, chunk) ->
  sail_run handle (Sail.pmpCheck pa chunk (ST.Load ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run handle (Sail.within_mmio_readable pa chunk) (s, mem) true (s, mem) tmmio ->
  sail_run handle (Sail.mmio_read (ST.Load ST.Data) pa chunk)
    (s, mem) (Values.Err (pa, ST.E_Load_Access_Fault tt)) (s, mem) tread ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.Load ST.Data) ST.PBMT_PMA priv pa width false false false false)
    (s, mem) (Values.Err (pa, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros pa mem [-> | [-> | [-> | ->]]] Hpma Hsplit Hpmp Hmmio Hread.
  all: eexists; unfold Sail.checked_mem_read.
  all: eapply run_lift_then_catch; [intros T e [regs physical]; reflexivity | exact Hpma |].
  all: cbn beta iota zeta; rewrite mr_bind_return.
  all: rewrite Hsplit, mr_lift_return, mr_bind_return; cbn beta iota zeta.
  all: cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags].
  all: rewrite mr_lift_return, mr_bind_return; cbn beta iota zeta.
  all: cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  all: rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_assert_true, mr_lift_return, mr_bind_return.
  all: cbn [Sail.bits_of_physaddr]; change (0 * chunk) with 0.
  all: rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
  all: eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hpmp |].
  all: cbn beta iota zeta; rewrite mr_seq_return.
  all: eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hmmio |].
  all: cbn beta iota zeta.
  all: eapply ScalarAccessBoardClintCheckedRead.scalar_clint_run_lift_then_catch4;
    [intros T e [regs physical]; reflexivity | exact Hread | constructor].
Qed.

Local Lemma scalar_clint_split_checked_first_write addr sys s priv width count chunk
    (data : mword (8 * width)) tpma tpmp tmmio twrite :
  let pa := ST.Physaddr addr in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  count = 1 \/ count = 2 \/ count = 4 \/ count = 8 ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA priv pa width false)
    (s, mem) (Values.Ok split_info) (s, mem) tpma ->
  Sail.split_misaligned pa width (ST.Phys_Mem_Access_Info_granule_size_exp split_info)
    (ST.Phys_Mem_Access_Info_splittable split_info) = ST.returnM (count, chunk) ->
  sail_run handle (Sail.pmpCheck pa chunk (ST.Store ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run handle (Sail.within_mmio_writable pa chunk) (s, mem) true (s, mem) tmmio ->
  sail_run handle (Sail.mmio_write pa chunk (@scalar_write_chunk width chunk data 0))
    (s, mem) (Values.Err (pa, ST.E_SAMO_Access_Fault tt)) (s, mem) twrite ->
  exists trace, sail_run handle
    (Sail.checked_mem_write pa width data (ST.Store ST.Data) ST.PBMT_PMA priv tt false false false)
    (s, mem) (Values.Err (pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace.
Proof.
  intros pa mem [-> | [-> | [-> | ->]]] Hpma Hsplit Hpmp Hmmio Hwrite.
  all: eexists; unfold Sail.checked_mem_write.
  all: eapply run_lift_then_catch; [intros T e [regs physical]; reflexivity | exact Hpma |].
  all: cbn beta iota zeta; rewrite mr_bind_return.
  all: rewrite Hsplit, mr_lift_return, mr_bind_return; cbn beta iota zeta.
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

Theorem scalar_exact_board_clint_split_window_checked_load_fault pa w chunk cs priv tlb sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  scalar_clint_window_narrow_split pa w chunk ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa chunk AccLoad = true ->
  exists trace,
    sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) (width_bytes_Z w) false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa w
      [scalar_clint_window_load_fault_txn pa chunk] (LoadFault ExcLoadAccessFault pa tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_window_load_fault_txn pa chunk] sys sys.
Proof.
  intros mem eff Hscope Hhart Hbare Hregions Hpmp Hlegal Hallow.
  pose proof Hscope as (_ & Hchunk & Hrange & Halign & _).
  pose proof (scalar_clint_window_split_first_range pa w chunk Hscope) as Hfirst.
  pose proof (scalar_clint_split_width_range chunk) as Hsize.
  destruct (scalar_clint_narrow_window_mmio_load pa chunk sys s Hchunk Hfirst Hhart)
    as (tread & Hread).
  destruct (ScalarAccessBoardExactPmaClintNarrowWindowPhysical.scalar_clint_narrow_window_mmio_flag
    false pa chunk s mem Hfirst Hhart) as (tmmio & Hmmio).
  destruct (scalar_clint_split_sail_pma pa w false (pmp_sail_priv eff) s mem Hrange Halign Hregions)
    as (tpma & Hpma).
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa (width_bytes_Z chunk) eff AccLoad Hpmp Hlegal ltac:(unfold bv_modulus; lia))
    as (tpmp & Hpmp_run).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z chunk) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) eff pa chunk AccLoad))
    (s, mem) tpmp) in Hpmp_run.
  rewrite Hallow in Hpmp_run.
  destruct (scalar_clint_split_checked_first_read pa sys s (pmp_sail_priv eff) (width_bytes_Z w)
    (Z.of_nat (scalar_clint_window_split_count w chunk)) (width_bytes_Z chunk)
    tpma tpmp tmmio tread (scalar_clint_split_counts pa w chunk Hscope) Hpma
    (scalar_clint_split_sail_shape pa w chunk Hscope) Hpmp_run Hmmio Hread)
    as (trace & Hchecked).
  exists trace. split.
  - now apply sail_mem_read_clint_from_checked_fault.
  - now apply scalar_exact_board_clint_split_window_source_load_fault.
Qed.

Theorem scalar_exact_board_clint_split_window_checked_store_fault pa w chunk (source : word64) cs priv tlb sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  let n := scalar_clint_window_split_count w chunk in
  scalar_clint_window_narrow_split pa w chunk ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (forall i, 0 <= i < Z.of_nat n ->
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (i * width_bytes_Z chunk)) chunk AccStore = true) ->
  exists tea twrite,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) (width_bytes_Z w) ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) (width_bytes_Z w) (scalar_store_payload w source) ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) twrite /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w source)
      [scalar_clint_window_store_fault_txn pa chunk source] (StoreFault ExcStoreAccessFault pa [] tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_window_store_fault_txn pa chunk source] sys sys.
Proof.
  intros mem eff ps n Hscope Hhart Hbare Hregions Hpmp Hlegal Hallow.
  pose proof Hscope as (_ & Hchunk & Hrange & Halign & _).
  pose proof (scalar_exact_board_clint_split_window_source_store_fault pa w chunk source cs priv tlb sys
    Hscope Hbare Hallow) as Hsource.
  pose proof (scalar_clint_split_counts pa w chunk Hscope) as Hcounts.
  cbv zeta in Hcounts. fold n in Hcounts.
  pose proof (scalar_clint_window_narrow_split_count pa w chunk Hscope) as Hn.
  fold n in Hn.
  pose proof (scalar_clint_split_width_range chunk) as Hsize.
  destruct (scalar_clint_split_sail_pma pa w true ps s mem Hrange Halign Hregions) as (tpma & Hpma).
  pose proof (scalar_clint_split_sail_shape pa w chunk Hscope) as Hsplit.
  fold n in Hsplit.
  assert (Hperm : forall addr, pmp_check (csr_pmp cs) eff addr chunk AccStore = true ->
    exists trace, sail_run handle (Sail.pmpCheck (ST.Physaddr addr) (width_bytes_Z chunk) (ST.Store ST.Data) ps)
      (s, mem) None (s, mem) trace).
  { intros addr Hallowed.
    destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
      addr (width_bytes_Z chunk) eff AccStore Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (trace & Hrun).
    change (sail_run handle (Sail.pmpCheck (ST.Physaddr addr) (width_bytes_Z chunk) (ST.Store ST.Data) ps)
      (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff addr chunk AccStore))
      (s, mem) trace) in Hrun.
    rewrite Hallowed in Hrun. now exists trace. }
  assert (Hchunks : forall i, 0 <= i < Z.of_nat n ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * width_bytes_Z chunk)) in
    exists tp tm,
      sail_run handle (Sail.pmpCheck addr (width_bytes_Z chunk) (ST.Store ST.Data) ps) (s, mem) None (s, mem) tp /\
      sail_run handle (Sail.within_mmio_writable addr (width_bytes_Z chunk)) (s, mem) true (s, mem) tm).
  { intros i Hi addr. unfold addr. rewrite sail_scalar_address_offset.
    destruct (Hperm _ (Hallow i Hi)) as (tp & Hp).
    pose proof (scalar_clint_window_split_chunk_range pa w chunk i Hscope Hi) as Hbounds.
    destruct (ScalarAccessBoardExactPmaClintNarrowWindowPhysical.scalar_clint_narrow_window_mmio_flag
      true (bv_add_Z pa (i * width_bytes_Z chunk)) chunk s mem Hbounds Hhart) as (tm & Hm).
    exists tp, tm. exact (conj Hp Hm). }
  assert (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs physical]. reflexivity. }
  destruct n as [|more]; [lia|].
  destruct (sail_scalar_mmio_announce_from_chunks handle Hnoextra (width_bytes_Z w) more (width_bytes_Z chunk)
    ps ST.PBMT_PMA pa (s, mem) split_info tpma Hpma Hsplit Hchunks) as (tea & Hea).
  destruct (Hchunks 0 ltac:(lia)) as (tpl & tml & Hpl & Hml).
  cbv beta iota zeta in Hpl, Hml.
  rewrite Z.mul_0_l, !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero in Hpl, Hml.
  destruct (scalar_clint_split_mmio_reject_write pa chunk
    (@scalar_write_chunk (width_bytes_Z w) (width_bytes_Z chunk) (scalar_store_payload w source) 0)
    sys s Hchunk (scalar_clint_window_split_first_range pa w chunk Hscope) Hhart) as (td & Hd).
  destruct (scalar_clint_split_checked_first_write pa sys s ps (width_bytes_Z w)
    (Z.of_nat (Datatypes.S more)) (width_bytes_Z chunk) (scalar_store_payload w source)
    tpma tpl tml td Hcounts Hpma Hsplit Hpl Hml Hd) as (twrite & Hwrite).
  exists tea, (twrite ++ []). split; [exact Hea|]. split.
  - unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
    eapply sail_run_bind; [exact Hwrite|]. cbn beta iota zeta. constructor.
  - exact Hsource.
Qed.

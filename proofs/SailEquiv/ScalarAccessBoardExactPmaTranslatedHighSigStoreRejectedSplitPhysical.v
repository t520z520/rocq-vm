(** * Generated high SIG rejection on split five- and seven-byte writes *)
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

Local Lemma scalar_sig_split_checked_first_write addr sys s priv width count chunk
    (data : mword (8 * width)) tpma tpmp tmmio twrite :
  let pa := ST.Physaddr addr in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  count = 5 \/ count = 7 ->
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
  intros pa mem [-> | ->] Hpma Hsplit Hpmp Hmmio Hwrite.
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


From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaTranslatedHighSigStoreRejectedPhysical
  ScalarAccessBoardExactPmaClintTranslatedStoreValueFaultFragment
  ScalarAccessFaultAddress ScalarAccessOrdinaryTrapHandler ClockBridge PCBridge.

Lemma sail_sig_version_region_mmio_write_flag (pa : paddr) s mem :
  201326592 <= bv_unsigned pa < 201326624 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists trace, sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 1)
    (s, mem) true (s, mem) trace.
Proof.
  intros [Hlo Hhi] Hhart.
  assert (Hclint : (bv_unsigned pa + 1 <=? 34340864) = false) by (apply Z.leb_gt; lia).
  assert (Hsiglo : (201326592 <=? bv_unsigned pa) = true) by now apply Z.leb_le.
  assert (Hsighi : (bv_unsigned pa + 1 <=? 201326624) = true) by (apply Z.leb_le; lia).
  eexists. unfold Sail.within_mmio_writable, ST.Defs.or_boolM.
  change (Sail.get_config_rvfi tt) with false.
  eapply sail_run_bind with (v := false).
  - unfold Sail.within_clint.
    change (ST.not Sail.plat_have_clint) with false.
    eapply SailRunNext; [reflexivity|]. cbn beta iota zeta. rewrite Hhart, (ScalarAccessGeometry.scalar_uint64 pa).
    match goal with
    | |- sail_run _ ?body _ _ _ _ =>
      replace body with
        (ST.returnM ((33554432 <=? bv_unsigned pa) && (bv_unsigned pa + 1 <=? 34340864)))
        by reflexivity
    end.
    rewrite Hclint, Bool.andb_false_r. constructor.
  - cbn beta iota zeta.
    assert (Hsig : Sail.within_sig (ST.Physaddr pa) 1 = ST.returnM true).
    { unfold Sail.within_sig. rewrite (ScalarAccessGeometry.scalar_uint64 pa).
      change (ST.returnM ((201326592 <=? bv_unsigned pa) && (bv_unsigned pa + 1 <=? 201326624))
        = ST.returnM true). now rewrite Hsiglo, Hsighi. }
    now rewrite Hsig; constructor.
Qed.

Theorem sail_sig_version_split_checked_store_fault count
    (data : mword (8 * Z.of_nat (S count))) cs priv sys s :
  let pa := scalar_board_sig_version_write_pa_focused in
  let width := Z.of_nat (S count) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  (count = 4%nat \/ count = 6%nat) ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (forall i, 0 <= i < width ->
     pmp_check (csr_pmp cs) eff (bv_add_Z pa i) W1 AccStore = true) ->
  exists tea twrite,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) width ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) width data ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) twrite.
Proof.
  intros pa width mem eff ps Hcount Hid Hregions Hpmp Hlegal Hallow.
  assert (Hwidth : 0 < width <= 8).
  { unfold width. destruct Hcount as [-> | ->]; split; reflexivity || lia. }
  assert (Hshape : Sail.split_misaligned (ST.Physaddr pa) width 0 ST.CanSplit = ST.returnM (width, 1)).
  { unfold pa, width. destruct Hcount as [-> | ->]; reflexivity. }
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) width = false).
  { unfold pa, width. destruct Hcount as [-> | ->]; reflexivity. }
  assert (Hpma : pma_check_range cfg pa width AccStore false false = Some pma_mmio_attrs).
  { unfold pa, width. destruct Hcount as [-> | ->]; reflexivity. }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa width
    ltac:(lia) Hregions Hwidth) as (tpma & Hsail_pma).
  change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa width AccStore false false = Some pma_mmio_attrs) in Hpma.
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Halign in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA ps
      (ST.Physaddr pa) width false)
    (s, mem) (Values.Ok split_info) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  assert (Hchunks : forall i, 0 <= i < width ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * 1)) in
    exists tp tm,
      sail_run handle (Sail.pmpCheck addr 1 (ST.Store ST.Data) ps) (s, mem) None (s, mem) tp /\
      sail_run handle (Sail.within_mmio_writable addr 1) (s, mem) true (s, mem) tm).
  { intros i Hi addr. unfold addr. rewrite Z.mul_1_r, sail_scalar_address_offset.
    set (a := bv_add_Z pa i).
    destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
      a 1 eff AccStore Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (tp & Hp).
    change (sail_run handle (Sail.pmpCheck (ST.Physaddr a) 1 (ST.Store ST.Data) ps)
      (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff a W1 AccStore))
      (s, mem) tp) in Hp.
    assert (Hpassed : pmp_check (csr_pmp cs) eff a W1 AccStore = true) by exact (Hallow i Hi).
    rewrite Hpassed in Hp.
    assert (Ha : 201326592 <= bv_unsigned a < 201326624).
    { unfold a. rewrite bv_add_Z_unsigned.
      change (bv_unsigned pa) with 201326592.
      rewrite bv_wrap_small by (clear - Hi Hwidth; unfold bv_modulus; lia).
      clear - Hi Hwidth. lia. }
    destruct (sail_sig_version_region_mmio_write_flag a s mem Ha Hid) as (tm & Hm).
    exists tp, tm. split; assumption. }
  assert (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs physical]. reflexivity. }
  destruct (sail_scalar_mmio_announce_from_chunks handle Hnoextra width count 1
    ps ST.PBMT_PMA pa (s, mem) split_info (tpma ++ []) Hpriority Hshape Hchunks)
    as (tea & Hea).
  destruct (Hchunks 0 ltac:(lia)) as (tp & tm & Hp & Hm).
  cbv beta iota zeta in Hp, Hm.
  rewrite Z.mul_0_l, !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero in Hp, Hm.
  pose proof (sail_sig_version_rejected_store W1 s
    (@scalar_write_chunk width 1 data 0) ltac:(discriminate)) as Hdevice.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hdevice) as Hwrite.
  assert (Hcounts : width = 5 \/ width = 7).
  { unfold width. destruct Hcount as [-> | ->]; intuition reflexivity. }
  destruct (scalar_sig_split_checked_first_write pa sys s ps width width 1 data
    (tpma ++ []) tp tm _ Hcounts Hpriority Hshape Hp Hm Hwrite) as (twrite & Hchecked).
  exists tea, (twrite ++ []). split; [exact Hea|].
  unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
  eapply sail_run_bind with (tr1 := twrite) (tr2 := []); [exact Hchecked|].
  cbn beta iota zeta. constructor.
Qed.

From RocqVMProofs.SailEquiv Require Import ScalarAccessReadPmp.

Lemma scalar_sig_split_store_permitted_at cs eff count i :
  (count = 4%nat \/ count = 6%nat) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore
    scalar_board_sig_version_write_pa_focused (S count) pma_mmio_attrs) = None ->
  0 <= i < Z.of_nat (S count) ->
  pmp_check (csr_pmp cs) eff (bv_add_Z scalar_board_sig_version_write_pa_focused i) W1 AccStore = true.
Proof.
  intros Hcount Hallow Hi.
  set (base := scalar_board_sig_version_write_pa_focused) in *.
  set (addr := bv_add_Z base i).
  set (passed := pmp_check (csr_pmp cs) eff addr W1 AccStore).
  assert (Hodd : scalar_aligned_odd_range base (S count) = false).
  { unfold base. destruct Hcount as [-> | ->]; reflexivity. }
  assert (Hwidth : scalar_uniform_width base (S count) = W1).
  { unfold base. destruct Hcount as [-> | ->]; reflexivity. }
  eapply ScalarAccessReadPmp.scalar_no_denied_member; [exact Hallow|].
  unfold scalar_physical_checks. rewrite Hodd, Hwidth. cbn [width_bytes].
  rewrite Nat.div_1_r. apply in_map_iff. exists (Z.to_nat i). split.
  - rewrite Nat.mul_1_r, Z2Nat.id by lia. reflexivity.
  - apply in_seq. lia.
Qed.

Theorem sail_sig_translated_store_version_split_rejected
    va count (data : mword (8 * Z.of_nat (S count))) ai cs priv sys pre translated ttrans tpage :
  let width := Z.of_nat (S count) in
  let pa := scalar_board_sig_version_write_pa_focused in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  (count = 4%nat \/ count = 6%nat) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa (S count) pma_mmio_attrs) = None ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tpage ->
  exists trace,
    sail_run handle
      (Sail.translate_and_write_value (ST.Virtaddr va) width data
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros width pa mem eff ctx Hreject Hallow Hpriv Hgva Hid Hregions Hpmp Hlegal Htranslate Hpage.
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa (translated, mem) tpage Hpage) as Haddr.
  assert (Hfaultaddr : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
  rewrite Hfaultaddr in Haddr.
  destruct (sail_sig_version_split_checked_store_fault count data cs priv sys translated
    Hreject Hid Hregions Hpmp Hlegal
    (fun i Hi => scalar_sig_split_store_permitted_at cs eff count i Hreject Hallow Hi)) as (tea & twrite & Hea & Hwrite).
  fold width pa mem eff in Hea, Hwrite. rewrite <- Hpriv in Hea, Hwrite.
  exact (sail_clint_translated_store_value_fault_fragment board va pa pa va width
    data ai pre translated translated mem mem ttrans tea twrite tpage
    Hgva Htranslate Hea Hwrite Haddr).
Qed.

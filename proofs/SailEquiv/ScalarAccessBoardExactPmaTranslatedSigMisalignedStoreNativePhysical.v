(** * Generated first-fragment native rejection for a misaligned SIG W8 store *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn SailPhysicalBus
  SailScalarPhysicalBus SailScalarPhysicalBusEmbed HartStateEquiv PmpEquiv
  ScalarAccessPmpScan Sv39EquivPmpScan ScalarAccessPmaRangeComposition
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultMmio
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultSource
  ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaClintWordOddOffsetStoreFault
  ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintSplitWindowPhysical
  ScalarAccessGeometry
  ScalarAccessBoardClintCheckedRead
  ScalarAccessMmioStoreWidth ScalarAccessWriteLoop ScalarAccessWriteAnnounce MemMisalignedMacro
  ScalarAccessBoardExactPmaTranslatedSigMisalignedStorePmpPlan
  ScalarAccessBoardExactPmaTranslatedSigMisalignedStorePmpPhysical.

Open Scope Z_scope.

Local Definition sig_board := sail_rva20s64_board_config 0x80000000.
Local Definition sig_handle := sail_scalar_physical_effects sig_board.
Local Definition sig_split_info := ST.Build_Phys_Mem_Access_Info ST.CanSplit 0.

Theorem scalar_exact_board_sig_misaligned_rejected_fragment_mmio pa w
    (data : mword (8 * width_bytes_Z w)) sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  (1 <= width_bytes w <= 4)%nat ->
  0x0C000000 <= bv_unsigned pa ->
  bv_unsigned pa + width_bytes_Z w <= 0x0C000020 ->
  scalar_sig_native_store_target pa w = ScalarSigRejected ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tmmio twrite,
    sail_run sig_handle (Sail.within_mmio_writable (ST.Physaddr pa) (width_bytes_Z w))
      (s, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) true
      (s, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) tmmio /\
    sail_run sig_handle (Sail.mmio_write (ST.Physaddr pa) (width_bytes_Z w) data)
      (s, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
      (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt))
      (s, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) twrite.
Proof.
  intros mem Hlen Hlo Hhi Hreject Hhart.
  assert (Hrange : range_contains sail_sig_base sail_sig_size pa w = true).
  { unfold range_contains. apply bool_decide_true.
    change (0x0C000000 <= bv_unsigned pa /\ bv_unsigned pa + width_bytes_Z w <= 0x0C000020).
    exact (conj Hlo Hhi). }
  eapply scalar_exact_board_translated_aligned_sig_store_rejected_mmio; eauto.
Qed.

Local Lemma scalar_sig_misaligned_checked_first_write addr sys s priv width count chunk info
    (data : mword (8 * width)) tpma tpmp tmmio twrite :
  let pa := ST.Physaddr addr in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  (count = 1 \/ count = 2 \/ count = 4 \/ count = 8) ->
  sail_run sig_handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA priv pa width false)
    (s, mem) (Values.Ok info) (s, mem) tpma ->
  Sail.split_misaligned pa width
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (count, chunk) ->
  sail_run sig_handle (Sail.pmpCheck pa chunk (ST.Store ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run sig_handle (Sail.within_mmio_writable pa chunk) (s, mem) true (s, mem) tmmio ->
  sail_run sig_handle (Sail.mmio_write pa chunk (@scalar_write_chunk width chunk data 0))
    (s, mem) (Values.Err (pa, ST.E_SAMO_Access_Fault tt)) (s, mem) twrite ->
  exists trace, sail_run sig_handle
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

(** All PMP checks may pass while the first native SIG store decoder rejects.
    This theorem exposes both generated phases: announcement succeeds, then
    the first native chunk faults before any device write commits. *)
Theorem scalar_exact_board_sig_misaligned_w8_native_first_rejected_store_physical
    (pa : paddr) cs priv sys s (source : word64) :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let chunk := scalar_uniform_width pa 8%nat in
  range_contains sail_sig_base sail_sig_size pa W8 = true ->
  is_aligned pa W8 = false ->
  scalar_sig_native_store_target pa chunk = ScalarSigRejected ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s -> sv39_pmp_addresses_legal (csr_pmp cs) ->
  (forall i, 0 <= i < Z.of_nat (8%nat / width_bytes chunk) ->
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (i * width_bytes_Z chunk)) chunk AccStore = true) ->
  exists tea twrite,
    sail_run sig_handle (Sail.mem_write_ea (ST.Physaddr pa) 8 (pmp_sail_priv eff)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run sig_handle (Sail.mem_write_value (ST.Physaddr pa) 8
      (scalar_store_payload W8 source) (pmp_sail_priv eff)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) twrite.
Proof.
  intros mem eff chunk Hrange Halign Hreject Hhart Hregions Hpmp Hlegal Hallow.
  destruct (scalar_sig_misaligned_w8_pmp_chunk_plan cs eff pa Halign)
    as (count & Hsplit & _).
  assert (Hrange' : 0x0C000000 <= bv_unsigned pa /\ bv_unsigned pa + 8 <= 0x0C000020).
  { unfold range_contains in Hrange. apply bool_decide_eq_true in Hrange.
    change (0x0C000000 <= bv_unsigned pa /\ bv_unsigned pa + 8 <= 0x0C000020) in Hrange.
    exact Hrange. }
  assert (Hwidth : (1 <= width_bytes chunk <= 4)%nat).
  { assert (Hnot8 : scalar_uniform_width pa 8%nat <> W8).
    { intro Hwide. unfold scalar_uniform_width in Hwide. cbn beta zeta in Hwide.
      replace (Z.of_nat 8 mod 8 =? 0) with true in Hwide by reflexivity.
      replace (Z.of_nat 8 mod 4 =? 0) with true in Hwide by reflexivity.
      replace (Z.of_nat 8 mod 2 =? 0) with true in Hwide by reflexivity.
      destruct (bv_unsigned pa mod 8 =? 0) eqn:E.
      - apply Z.eqb_eq in E.
        assert (Haligned : is_aligned pa W8 = true).
        { unfold is_aligned. cbn [width_bytes_Z]. apply bool_decide_true. exact E. }
        unfold Sail.is_aligned_paddr in Halign. cbn beta iota zeta in Halign.
        change (is_aligned pa W8 = false) in Halign. congruence.
      - cbn [andb] in Hwide.
        destruct (bv_unsigned pa mod 4 =? 0); cbn [andb] in Hwide; [discriminate|].
        destruct (bv_unsigned pa mod 2 =? 0); cbn [andb] in Hwide; discriminate. }
    unfold chunk. destruct (scalar_uniform_width pa 8%nat); cbn [width_bytes] in *; try lia; contradiction. }
  assert (Hcount : count = Z.of_nat (8%nat / width_bytes chunk)).
  { change (Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat 8%nat) 0 ST.CanSplit =
      ST.returnM (count, width_bytes_Z chunk)) in Hsplit.
    rewrite (sail_scalar_native_width_agrees pa 8 ltac:(lia)
      ltac:(unfold scalar_aligned_odd_range; rewrite Bool.andb_false_r; reflexivity)) in Hsplit.
    inversion Hsplit. unfold chunk. reflexivity. }
  assert (Hcount_pos : 0 < count) by (rewrite Hcount; destruct chunk; cbn [width_bytes]; lia).
  assert (HwidthZ : 0 < width_bytes_Z chunk <= 4).
  { unfold width_bytes_Z. lia. }
  assert (Hrange_pma : 0 <= bv_unsigned pa /\ bv_unsigned pa + 8 <= 18446744073709551616) by lia.
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa 8
    ltac:(lia) Hregions ltac:(lia)) as (tpma & Hsail_pma).
  pose proof (scalar_exact_board_sig_store_aperture_pma pa W8 Hrange) as Hpma.
  change (pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa 8 AccStore false false = Some pma_mmio_attrs) in Hpma.
  assert (Hphys_align : Sail.is_aligned_paddr (ST.Physaddr pa) 8 = false).
  { exact (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_sail_alignment pa W8 Halign). }
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Hphys_align in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    sig_board (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run sig_handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA
      (pmp_sail_priv eff) (ST.Physaddr pa) 8 false)
    (s, mem) (Values.Ok sig_split_info) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  assert (Hchunks : forall i, 0 <= i < count ->
    let addr := @add_vec_int 64 pa (i * width_bytes_Z chunk) in
    exists tp tm,
      sail_run sig_handle (Sail.pmpCheck (ST.Physaddr addr) (width_bytes_Z chunk)
        (ST.Store ST.Data) (pmp_sail_priv eff)) (s, mem) None (s, mem) tp /\
      sail_run sig_handle (Sail.within_mmio_writable (ST.Physaddr addr)
        (width_bytes_Z chunk)) (s, mem) true (s, mem) tm).
  { intros i Hi addr. unfold addr.
    destruct (sail_scalar_pmp_scan_from_table_on_board sig_board (sys_rom sys) cs s
      (sys_ram sys) (bv_add_Z pa (i * width_bytes_Z chunk)) (width_bytes_Z chunk)
      eff AccStore Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (tp & Hp).
    change (sail_run sig_handle
      (Sail.pmpCheck (ST.Physaddr (bv_add_Z pa (i * width_bytes_Z chunk)))
        (width_bytes_Z chunk) (ST.Store ST.Data) (pmp_sail_priv eff))
      (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff
        (bv_add_Z pa (i * width_bytes_Z chunk)) chunk AccStore)) (s, mem) tp) in Hp.
    rewrite (Hallow i ltac:(rewrite Hcount in Hi; exact Hi)) in Hp.
    assert (Haddr : @add_vec_int 64 pa (i * width_bytes_Z chunk) =
      bv_add_Z pa (i * width_bytes_Z chunk)) by (rewrite sail_scalar_address_offset; reflexivity).
    assert (Hcountmax : count <= 8).
    { rewrite Hcount. destruct chunk; cbn [width_bytes]; lia. }
    assert (Hoffset : 0 <= i * width_bytes_Z chunk < 64) by
      (pose proof Hi; pose proof Hcountmax; pose proof HwidthZ; nia).
    assert (Hsmall : 0 <= bv_unsigned pa + i * width_bytes_Z chunk < bv_modulus 64).
    { pose proof (bv_unsigned_in_range 64 pa). unfold bv_modulus in *. nia. }
    assert (Hbounds : 0x0C000000 <= bv_unsigned (bv_add_Z pa (i * width_bytes_Z chunk)) /\
      bv_unsigned (bv_add_Z pa (i * width_bytes_Z chunk)) + width_bytes_Z chunk <= 0x0C000020).
    { rewrite bv_add_Z_unsigned. rewrite bv_wrap_small by exact Hsmall.
      unfold width_bytes_Z. destruct chunk; cbv [width_bytes] in *; try contradiction; lia. }
    destruct (sail_sig_native_fragment_mmio_writable
      (bv_add_Z pa (i * width_bytes_Z chunk)) (width_bytes chunk) s mem
      (proj1 Hbounds) (proj2 Hbounds) Hwidth Hhart) as (tm & Hm).
    exists tp, tm. rewrite Haddr. split; [exact Hp|exact Hm].
  }
  assert (Hnoextra : forall T (e : ST.exception) st, sig_handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs physical]. reflexivity. }
  assert (Hannounce_count : Z.of_nat (S (Z.to_nat count - 1)) = count).
  { replace (S (Z.to_nat count - 1)) with (Z.to_nat count) by lia.
    rewrite Z2Nat.id by lia. reflexivity. }
  assert (Hannounce_split : Sail.split_misaligned (ST.Physaddr pa) 8
      (ST.Phys_Mem_Access_Info_granule_size_exp sig_split_info)
      (ST.Phys_Mem_Access_Info_splittable sig_split_info) =
      ST.returnM (Z.of_nat (S (Z.to_nat count - 1)), width_bytes_Z chunk)).
  { change (Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat 8%nat) 0 ST.CanSplit =
        ST.returnM (Z.of_nat (S (Z.to_nat count - 1)), width_bytes_Z chunk)).
    rewrite Hannounce_count. exact Hsplit. }
  assert (Hannounce_chunks : forall i, 0 <= i < Z.of_nat (S (Z.to_nat count - 1)) ->
      let addr := ST.Physaddr (@add_vec_int 64 pa (i * width_bytes_Z chunk)) in
      exists tp tm,
        sail_run sig_handle (Sail.pmpCheck addr (width_bytes_Z chunk)
          (ST.Store ST.Data) (pmp_sail_priv eff)) (s, mem) None (s, mem) tp /\
        sail_run sig_handle (Sail.within_mmio_writable addr (width_bytes_Z chunk))
          (s, mem) true (s, mem) tm).
  { intros i Hi. apply Hchunks. rewrite Hannounce_count in Hi. exact Hi. }
  destruct (sail_scalar_mmio_announce_from_chunks sig_handle Hnoextra 8
    (Z.to_nat count - 1)%nat (width_bytes_Z chunk) (pmp_sail_priv eff) ST.PBMT_PMA
    pa (s, mem) sig_split_info (tpma ++ []) Hpriority Hannounce_split Hannounce_chunks) as (tea & Hea).
  destruct (Hchunks 0 ltac:(lia)) as (tp & tm & Hp & Hm).
  cbv beta iota zeta in Hp, Hm.
  rewrite Z.mul_0_l, !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero in Hp, Hm.
  destruct (scalar_exact_board_sig_misaligned_rejected_fragment_mmio pa chunk
    (@scalar_write_chunk 8 (width_bytes_Z chunk) (scalar_store_payload W8 source) 0)
    sys s ltac:(exact Hwidth) (proj1 Hrange') ltac:(lia) Hreject Hhart)
    as (td & treject & Hreject_mmio & Hreject_write).
  destruct (@scalar_sig_misaligned_checked_first_write pa sys s (pmp_sail_priv eff)
    8 count (width_bytes_Z chunk) sig_split_info (scalar_store_payload W8 source)
    (tpma ++ []) tp tm treject
    ltac:(destruct chunk; cbn [width_bytes] in *; lia)
    Hpriority Hsplit Hp Hm Hreject_write) as (twrite & Hwrite).
  exists tea, (twrite ++ []). split; [exact Hea|].
  unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
  eapply sail_run_bind; [exact Hwrite|]. cbn beta iota zeta. constructor.
Qed.

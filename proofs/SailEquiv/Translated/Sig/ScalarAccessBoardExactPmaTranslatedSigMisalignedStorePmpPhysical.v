(** * Generated physical announcement of a first PMP fault in an unaligned SIG W8 store *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus SailScalarPhysicalBusEmbed HartStateEquiv PmpEquiv
  ScalarAccessPmpScan Sv39EquivPmpScan ScalarAccessPmaRangeComposition
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultSource
  ScalarAccessBoardExactPmaClintSplitWindowPhysical
  ScalarAccessBoardExactPmaClintW8SecondPmpStore
  ScalarAccessBoardExactPmaTranslatedSigMisalignedStorePmpPlan
  ScalarAccessSourceGeometry ScalarAccessGeometry.

Open Scope Z_scope.

Local Definition sig_board := sail_rva20s64_board_config 0x80000000.
Local Definition sig_handle := sail_scalar_physical_effects sig_board.
Local Definition sig_split_info := ST.Build_Phys_Mem_Access_Info ST.CanSplit 0.

(** Generated `within_mmio_writable` accepts any native-width fragment fully
    contained in the board's SIG aperture. *)
Lemma sail_sig_native_fragment_mmio_writable (pa : paddr) (len : nat) s mem :
  0x0C000000 <= bv_unsigned pa ->
  bv_unsigned pa + Z.of_nat len <= 0x0C000020 ->
  (1 <= len <= 4)%nat ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists trace, sail_run sig_handle (Sail.within_mmio_writable (ST.Physaddr pa) (Z.of_nat len))
    (s, mem) true (s, mem) trace.
Proof.
  intros Hlo Hhi Hlen Hhart.
  assert (Hclint : (bv_unsigned pa + Z.of_nat len <=? 34340864) = false).
  { apply Z.leb_gt. lia. }
  assert (Hsiglo : (201326592 <=? bv_unsigned pa) = true).
  { apply Z.leb_le. exact Hlo. }
  assert (Hsighi : (bv_unsigned pa + Z.of_nat len <=? 201326624) = true).
  { apply Z.leb_le. exact Hhi. }
  eexists. unfold Sail.within_mmio_writable, ST.Defs.or_boolM.
  change (Sail.get_config_rvfi tt) with false.
  eapply sail_run_bind with (v := false).
  - unfold Sail.within_clint.
    change (ST.not Sail.plat_have_clint) with false.
    eapply SailRunNext; [reflexivity|]. cbn beta iota zeta.
    rewrite Hhart, (ScalarAccessGeometry.scalar_uint64 pa).
    match goal with
    | |- sail_run _ ?body _ _ _ _ =>
      replace body with
        (ST.returnM ((33554432 <=? bv_unsigned pa) &&
          (bv_unsigned pa + Z.of_nat len <=? 34340864))) by reflexivity
    end.
    rewrite Hclint, Bool.andb_false_r. constructor.
  - cbn beta iota zeta.
    assert (Hsig : Sail.within_sig (ST.Physaddr pa) (Z.of_nat len) = ST.returnM true).
    { unfold Sail.within_sig. rewrite (ScalarAccessGeometry.scalar_uint64 pa).
      change (ST.returnM ((201326592 <=? bv_unsigned pa) &&
        (bv_unsigned pa + Z.of_nat len <=? 201326624)) = ST.returnM true).
      now rewrite Hsiglo, Hsighi. }
    now rewrite Hsig; constructor.
Qed.

(** This proof keeps the physical check associated with the source planner:
    the first false native chunk is announced by generated [mem_write_ea],
    while all prior PMP checks and device-writable checks pass. *)
Theorem scalar_exact_board_sig_misaligned_w8_store_first_pmp_fault_physical
    (pa : paddr) cs priv sys s fault :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let chunk := scalar_uniform_width pa 8%nat in
  range_contains sail_sig_base sail_sig_size pa W8 = true ->
  is_aligned pa W8 = false ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccStore pa 8 pma_mmio_attrs) = Some fault ->
  exists trace,
    sail_run sig_handle (Sail.mem_write_ea (ST.Physaddr pa) 8 (pmp_sail_priv eff)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt)) (s, mem) trace.
Proof.
  intros mem eff chunk Hrange Halign Hhart Hregions Hpmp Hlegal Hdenied.
  destruct (scalar_sig_misaligned_w8_first_pmp_chunk cs eff pa fault Halign Hdenied)
    as (count & denied & actual_chunk & Hsplit & Hindex & Hfault & Hfailed & Hprefix).
  assert (Hchunk : actual_chunk = chunk).
  { destruct (scalar_sig_misaligned_w8_pmp_chunk_plan cs eff pa Halign)
      as (count' & Hsplit').
    rewrite Hsplit in Hsplit'. destruct Hsplit' as [Hshape _].
    injection Hshape as Hcount Hwidth. subst count'.
    unfold width_bytes_Z in Hwidth.
    apply Nat2Z.inj in Hwidth.
    change (actual_chunk = scalar_uniform_width pa 8%nat).
    destruct actual_chunk, (scalar_uniform_width pa 8%nat);
      cbn in Hwidth; try discriminate; reflexivity. }
  subst actual_chunk.
  pose proof Hrange as Hrange_bool.
  unfold range_contains in Hrange. apply bool_decide_eq_true in Hrange.
  change (0x0C000000 <= bv_unsigned pa /\ bv_unsigned pa + 8 <= 0x0C000020) in Hrange.
  assert (Hmod8 : (bv_unsigned pa mod 8 =? 0) = false).
  { unfold is_aligned in Halign. apply bool_decide_eq_false_1 in Halign.
    apply Z.eqb_neq. exact Halign. }
  assert (Hnot8 : chunk <> W8).
  { unfold chunk, scalar_uniform_width. cbn [width_bytes]. rewrite Hmod8.
    replace (8 mod 8 =? 0)%Z with true by reflexivity.
    replace (8 mod 4 =? 0)%Z with true by reflexivity.
    replace (8 mod 2 =? 0)%Z with true by reflexivity.
    cbn. destruct (bv_unsigned pa mod 4 =? 0); cbn; [discriminate|].
    destruct (bv_unsigned pa mod 2 =? 0); cbn; discriminate. }
  assert (Hwidth : (1 <= width_bytes chunk <= 4)%nat).
  { destruct chunk; cbn [width_bytes]; try lia; contradiction. }
  assert (Hcount : count = Z.of_nat (8 / width_bytes chunk)).
  { assert (Hodd : scalar_aligned_odd_range pa 8 = false).
    { unfold scalar_aligned_odd_range.
      change (((bv_unsigned pa mod 8 =? 0) &&
        ((8 =? 3) || (8 =? 5) || (8 =? 6) || (8 =? 7))) = false).
      rewrite Hmod8. reflexivity. }
    change (Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat 8%nat) 0 ST.CanSplit =
      ST.returnM (count, width_bytes_Z chunk)) in Hsplit.
    rewrite (sail_scalar_native_width_agrees pa 8 ltac:(lia) Hodd) in Hsplit.
    inversion Hsplit. reflexivity. }
  assert (Hmore : (0 < count)%Z) by (rewrite Hcount; destruct chunk; cbn [width_bytes]; lia).
  assert (HwidthZ : 0 < width_bytes_Z chunk <= 4) by
    (destruct chunk; cbv [width_bytes_Z width_bytes]; try lia; exfalso; apply Hnot8; reflexivity).
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa 8
    ltac:(lia) Hregions ltac:(lia)) as (tpma & Hsail_pma).
  pose proof (scalar_exact_board_sig_store_aperture_pma pa W8 Hrange_bool) as Hpma.
  change (pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa 8 AccStore false false = Some pma_mmio_attrs) in Hpma.
  assert (Hphys_align : Sail.is_aligned_paddr (ST.Physaddr pa) 8 = false).
  { exact (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_sail_alignment pa W8 Halign). }
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Hphys_align in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    sig_board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run sig_handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA
      (pmp_sail_priv eff) (ST.Physaddr pa) 8 false)
    (s, mem) (Values.Ok sig_split_info) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  assert (Hchunks : forall i, 0 <= i < denied ->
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
      (s, mem)
      (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff
        (bv_add_Z pa (i * width_bytes_Z chunk)) chunk AccStore)) (s, mem) tp) in Hp.
    assert (Haddr : @add_vec_int 64 pa (i * width_bytes_Z chunk) =
      bv_add_Z pa (i * width_bytes_Z chunk)) by (rewrite sail_scalar_address_offset; reflexivity).
    rewrite <- Haddr in Hp. rewrite (Hprefix i Hi) in Hp.
    assert (Hcountmax : count <= 8).
    { rewrite Hcount. destruct chunk; cbn [width_bytes]; lia. }
    assert (Hoffset : 0 <= i * width_bytes_Z chunk < 64) by
      (pose proof Hindex; pose proof Hi; pose proof Hcountmax; pose proof HwidthZ; nia).
    assert (Hsmall : 0 <= bv_unsigned pa + i * width_bytes_Z chunk < bv_modulus 64).
    { pose proof (bv_unsigned_in_range 64 pa). unfold bv_modulus in *. nia. }
    assert (Hbound : 0x0C000000 <= bv_unsigned (bv_add_Z pa (i * width_bytes_Z chunk)) /\
      bv_unsigned (bv_add_Z pa (i * width_bytes_Z chunk)) + width_bytes_Z chunk <= 0x0C000020).
    { rewrite bv_add_Z_unsigned. rewrite bv_wrap_small by
        exact Hsmall.
      unfold width_bytes_Z. destruct chunk; cbv [width_bytes] in *; try contradiction; lia. }
    destruct (sail_sig_native_fragment_mmio_writable
      (bv_add_Z pa (i * width_bytes_Z chunk)) (width_bytes chunk) s mem
      (proj1 Hbound) (proj2 Hbound) Hwidth Hhart) as (tm & Hm).
    exists tp, tm. split; [exact Hp|].
    change (sail_run sig_handle
      (Sail.within_mmio_writable
        (ST.Physaddr (@add_vec_int 64 pa (i * width_bytes_Z chunk)))
        (width_bytes_Z chunk)) (s, mem) true (s, mem) tm).
    now rewrite Haddr.
  }
  destruct (sail_scalar_pmp_scan_from_table_on_board sig_board (sys_rom sys) cs s
    (sys_ram sys) fault (width_bytes_Z chunk) eff AccStore Hpmp Hlegal
    ltac:(unfold bv_modulus; lia)) as (tfail & Hfail).
  change (sail_run sig_handle
    (Sail.pmpCheck (ST.Physaddr fault) (width_bytes_Z chunk)
      (ST.Store ST.Data) (pmp_sail_priv eff)) (s, mem)
    (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff fault chunk AccStore))
    (s, mem) tfail) in Hfail.
  rewrite Hfailed in Hfail.
  assert (Hfaultaddr : @add_vec_int 64 pa (denied * width_bytes_Z chunk) = fault)
    by (symmetry; exact Hfault).
  assert (Hfailat : sail_run sig_handle
    (Sail.pmpCheck (ST.Physaddr (@add_vec_int 64 pa (denied * width_bytes_Z chunk)))
      (width_bytes_Z chunk) (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (Some (ST.E_SAMO_Access_Fault tt)) (s, mem) tfail).
  { now rewrite Hfaultaddr. }
  assert (Hnatcount : Z.of_nat (S (8 / width_bytes chunk - 1)) = count).
  { rewrite Hcount. destruct chunk; cbn [width_bytes]; reflexivity. }
  rewrite <- Hnatcount in Hindex, Hsplit.
  destruct (sail_scalar_mmio_announce_first_pmp_fault sig_handle
    ltac:(intros T e [regs physical]; reflexivity) 8%Z
    (8 / width_bytes chunk - 1)%nat (width_bytes_Z chunk)
    (pmp_sail_priv eff) ST.PBMT_PMA pa (s, mem)
    sig_split_info (tpma ++ []) denied (ST.E_SAMO_Access_Fault tt) tfail
    Hindex Hpriority Hsplit Hfailat Hchunks) as (trace & Hrun).
  exists trace. now rewrite Hfaultaddr in Hrun.
Qed.

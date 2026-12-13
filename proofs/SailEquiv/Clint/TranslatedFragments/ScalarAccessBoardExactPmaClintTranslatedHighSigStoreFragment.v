(** * Generated high-page store to the SIG version register *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import SailInterruptGenerator Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintNarrowWindowPhysical
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaClintAlignedRejectedStoreSource.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed ScalarAccessPmaRangeComposition
  ScalarAccessGeometry ScalarAccessExecuteStore ScalarAccessBoardClintCheckedRead
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

From RocqVMProofs.SailEquiv Require Import HartStateEquiv PmpEquiv ScalarAccessPmpScan
  Sv39EquivPmpScan ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintNarrowCheckedRead ScalarAccessBoardExactPmaClintNarrowCheckedWrite
  ScalarAccessMmioStoreWidth ScalarAccessWriteAnnounce MemComposition.

From RocqVMProofs.SailEquiv Require Import SigEquiv ScalarAccessBoardSigStoreRouteFocused
  BoardMmioTrace ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessTranslateWrite ScalarAccessVirtualWrite ScalarAccessWriteBytes RamChunks
  ScalarAccessAlignedStorePmpRun ScalarAccessFaultAddress ScalarAccessTrapHandler
  ScalarAccessOrdinaryTrapHandler ClockBridge PCBridge ScalarAccessPmpRangeFault ScalarAccessDataPmaAccess
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondStore
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStore
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondStoreFragment
  ScalarAccessBoardExactPmaClintTranslatedWordStoreFaultFragment.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Definition pa : paddr := scalar_board_sig_version_write_pa_focused.

Local Lemma scalar_sig_version_mmio_flag sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists trace, sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 4)
    (s, mem) true (s, mem) trace.
Proof.
  intros mem Hid. eexists.
  unfold Sail.within_mmio_writable, ST.Defs.or_boolM.
  change (Sail.get_config_rvfi tt) with false.
  eapply sail_run_bind with (v := false).
  - unfold Sail.within_clint.
    change (ST.not Sail.plat_have_clint) with false.
    eapply SailRunNext; [reflexivity|]. cbn beta iota zeta. rewrite Hid.
    constructor.
  - cbn beta iota zeta.
    change (Sail.within_sig (ST.Physaddr pa) 4) with (ST.returnM true).
    eapply sail_run_bind with (v := true); constructor.
Qed.

Theorem scalar_exact_board_sig_version_checked_store_success (source : word64) cs priv sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z W4 in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  (exists trace, sail_run handle (Sail.mmio_write (ST.Physaddr pa) width (scalar_store_payload W4 source))
    (s, mem) (Values.Ok true) (s, mem) trace) ->
  exists ea_trace write_trace,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) width (pmp_sail_priv eff)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) ea_trace /\
    sail_run handle (Sail.checked_mem_write (ST.Physaddr pa) width (scalar_store_payload W4 source)
      (ST.Store ST.Data) ST.PBMT_PMA (pmp_sail_priv eff) tt false false false)
      (s, mem) (Values.Ok true) (s, mem) write_trace.
Proof.
  intros mem eff width Hhart Hregions Hpmp Hlegal Hallow (twrite & Hwrite).
  destruct (scalar_sig_version_mmio_flag sys s Hhart) as (tmmio & Hmmio).
  assert (Hsize : 0 < width <= 8) by (change (0 < 4 <= 8); split; [reflexivity | apply Z.lt_le_incl; reflexivity]).
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) width = true) by reflexivity.
  assert (Hpma : pma_check_range cfg pa width AccStore false false = Some pma_mmio_attrs)
    by (vm_compute; reflexivity).
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa width
    ltac:(split; [reflexivity | apply Z.le_refl]) Hregions Hsize) as (tpma & Hsail_pma).
  change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa width AccStore false false = Some pma_mmio_attrs) in Hpma.
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Halign in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) width false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa width eff AccStore Hpmp Hlegal ltac:(change (0 <= 4 < 18446744073709551616); split; [apply Z.lt_le_incl; reflexivity|reflexivity])) as (tpmp & Hpmp_run).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff pa W4 AccStore))
    (s, mem) tpmp) in Hpmp_run.
  rewrite Hallow in Hpmp_run.
  pose proof (sail_split_misaligned_aligned pa W4 0 ST.CannotSplit eq_refl) as Hsplit.
  assert (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs physical]. reflexivity. }
  destruct (sail_mem_write_ea_mmio_single handle Hnoextra pa (pmp_sail_priv eff) ST.PBMT_PMA
    (s, mem) (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0) W4 _ tpmp tmmio
    Halign Hpriority Hsplit Hpmp_run Hmmio) as (tea & Hea).
  destruct (sail_checked_mem_write_mmio_single handle Hnoextra pa (pmp_sail_priv eff) ST.PBMT_PMA
    (s, mem) (s, mem) (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0) W4 (scalar_store_payload W4 source)
    _ tpmp tmmio twrite
    Halign Hpriority Hsplit Hpmp_run Hmmio Hwrite) as (tchecked & Hchecked).
  exists tea, tchecked. exact (conj Hea Hchecked).
Qed.

Lemma scalar_clint_translated_high_sig_payload (source : word64) :
  let part := le_bytes_to_word64 (firstn 4 (skipn 4 (word_to_le_bytes W8 source))) in
  zext64 (scalar_store_payload W4 part) = part.
Proof.
  intros part. unfold part.
  pose proof (scalar_store_extract_byte_slice 4 4 0 source) as Hslice.
  change (bv_to_little_endian 4 8 (bv_unsigned (bv_extract 32 32 source)) =
    firstn 4 (skipn 4 (word_to_le_bytes W8 source))) in Hslice.
  rewrite <- Hslice. unfold le_bytes_to_word64.
  rewrite little_endian_to_bv_to_little_endian by lia.
  set (slice := bv_extract 32 32 source).
  pose proof (bv_unsigned_in_range 32 slice) as Hslice_range.
  change (0 <= bv_unsigned slice < 2 ^ 32) in Hslice_range.
  rewrite Z.mod_small by exact Hslice_range.
  change (zext64 (bv_extract 0 32 (Z_to_bv 64 (bv_unsigned slice))) =
    Z_to_bv 64 (bv_unsigned slice)).
  apply bv_eq. unfold zext64.
  rewrite bv_zero_extend_unsigned by lia.
  rewrite bv_extract_0_unsigned.
  change ((bv_unsigned slice mod 2 ^ 64) mod 2 ^ 32 = bv_unsigned slice mod 2 ^ 64).
  rewrite (Z.mod_small _ (2 ^ 64)) by lia.
  now apply Z.mod_small.
Qed.

Theorem sail_clint_translated_high_sig_store_fragment
    va (source : word64) cs priv sys pre translated ai ttrans :
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let bytes := firstn 4 (skipn 4 (word_to_le_bytes W8 source)) in
  let value := scalar_store_payload W4 (le_bytes_to_word64 bytes) in
  let txn := scalar_board_sig_version_store_txn_focused value in
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  exists trace,
    sail_run handle
      (Sail.translate_and_write_value (ST.Virtaddr va) 4
        (scalar_virtual_store_piece 8 (scalar_store_payload W8 source) 4 4)
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Ok true) (translated, mem) trace /\
    txn = (BusStore pa W4 (le_bytes_to_word64 (firstn 4 bytes)), BusOk (Z_to_bv 64 0)) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys /\
    board_mmio_trace board [txn] = [txn].
Proof.
  intros eff mem bytes value txn Hallow Hpriv Hid Hregions Hpmp Hlegal Htranslate.
  destruct (sail_sig_version_store_leaves_device_state (sys_sig sys) translated value)
    as (Hdevice & Htransaction).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hdevice) as Hphysical.
  set (tdevice := [SI.IEvent (SI.RegRead (ST.R_bitvector_64 ST.mhartid) None)
    (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated)]
      : list (SI.iEvent (fun _ : Type => ST.exception))).
  destruct (scalar_exact_board_sig_version_checked_store_success (le_bytes_to_word64 bytes)
    cs priv sys translated Hid Hregions Hpmp Hlegal Hallow (ex_intro _ tdevice Hphysical))
    as (tea & tchecked & Hea & Hchecked).
  fold mem eff in Hea, Hchecked. rewrite <- Hpriv in Hea, Hchecked.
  destruct (scalar_sail_board_sig_version_store_route_append_focused 0x80000000 sys [] value
    ltac:(constructor) ltac:(constructor)) as (Hroute & Htrace).
  exists (ttrans ++ tea ++ tchecked). split.
  - rewrite scalar_clint_translated_high_word_payload. fold bytes.
    exact (sail_translate_and_write_scalar_ram handle va pa 4 value ai
      ST.PBMT_PMA tt (pre, mem) (translated, mem) (translated, mem) ttrans tea tchecked Htranslate Hea Hchecked).
  - split; [|exact (conj Hroute Htrace)].
    assert (Hlength : length bytes = 4%nat).
    { unfold bytes. rewrite length_firstn, length_skipn, length_word_to_le_bytes. reflexivity. }
    rewrite firstn_all2 by (rewrite Hlength; apply Nat.le_refl).
    change ((BusStore pa W4 (zext64 value), BusOk (Z_to_bv 64 0)) =
      (BusStore pa W4 (le_bytes_to_word64 bytes), BusOk (Z_to_bv 64 0))).
    assert (Hvalue : zext64 value = le_bytes_to_word64 bytes).
    { unfold value, bytes. exact (scalar_clint_translated_high_sig_payload source). }
    now rewrite Hvalue.
Qed.

Theorem scalar_exact_board_clint_translated_high_sig_store
    cs priv tlb va second walk_low pa_low tlb_mid walk_high tlb'
    sys sys_walk after_walk (source : word64) :
  let eff := effective_priv cs priv AccStore in
  let bytes := word_to_le_bytes W8 source in
  let low := le_bytes_to_word64 (firstn 4 (firstn 4 bytes)) in
  let high := le_bytes_to_word64 (firstn 4 (firstn 4 (skipn 4 bytes))) in
  let txn_low := (BusStore pa_low W4 low, BusOk (Z_to_bv 64 0)) in
  let txn_high := (BusStore pa W4 high, BusOk (Z_to_bv 64 0)) in
  let written := scalar_clint_translated_word_store_committed sys_walk 0xBFFC low in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk_low sys sys_walk ->
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccStore = true ->
  translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high (TransOk pa tlb') ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk_high written after_walk ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  bv_unsigned pa_low = 0x0200BFFC /\
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 bytes
    (walk_low ++ txn_low :: walk_high ++ [txn_high]) (StoreOk [] tlb') /\
  bus_txns_step (bus_route_step board (MasterHart 0))
    (walk_low ++ txn_low :: walk_high ++ [txn_high]) sys after_walk.
Proof.
  intros eff bytes low high txn_low txn_high written Hva Hactive Hplan Hlow Hwalk_low
    Hwidth_low Hwindow_low Haccept_low Hallow_low Hhigh Hwalk_high Hallow_high.
  assert (Hsecond : second = (fst second, 4%nat)).
  { destruct (scalar_paged_w8_first_four_split va second Hplan) as [_ Hshape].
    pose proof (f_equal snd Hshape) as Hlen.
    destruct second as [address len]. cbn in Hlen |- *. now subst len. }
  assert (Hsource_second : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb_mid
    [second] (skipn 4 bytes) (walk_high ++ [txn_high]) (StoreOk [] tlb')).
  { rewrite Hsecond at 1.
    assert (Hchecks : scalar_physical_checks cs eff AccStore pa 4 pma_mmio_attrs = [(pa, W4, true)]).
    { unfold scalar_physical_checks.
      change (scalar_aligned_odd_range pa 4) with false.
      change (scalar_uniform_width pa 4) with W4.
      change ([(bv_add_Z pa 0, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 0) W4 AccStore)] =
        [(pa, W4, true)]).
      now rewrite bv_add_Z_0, Hallow_high. }
    replace (walk_high ++ [txn_high]) with (walk_high ++ [txn_high] ++ []) by now rewrite app_nil_r.
    eapply ScalarWriteRangesNext with (pa := pa) (attrs := pma_mmio_attrs)
      (sbuf' := []) (ts2 := [txn_high]).
    - exact Hhigh.
    - vm_compute. reflexivity.
    - cbv zeta. fold eff. now rewrite Hchecks.
    - cbv zeta. fold eff. rewrite Hchecks.
      exists None, [txn_high]. split; [apply ScalarWriteIoNext, ScalarWriteIoDone|split; reflexivity].
    - constructor. }
  set (part := firstn 4 (skipn 4 bytes)).
  set (value := scalar_store_payload W4 (le_bytes_to_word64 part)).
  assert (Htxn : scalar_board_sig_version_store_txn_focused value = txn_high).
  { assert (Hlength : length part = 4%nat).
    { unfold part, bytes. rewrite length_firstn, length_skipn, length_word_to_le_bytes. reflexivity. }
    change ((BusStore pa W4 (zext64 value), BusOk (Z_to_bv 64 0)) =
      (BusStore pa W4 (le_bytes_to_word64 (firstn 4 part)), BusOk (Z_to_bv 64 0))).
    assert (Hvalue : zext64 value = le_bytes_to_word64 part).
    { unfold value, part, bytes. exact (scalar_clint_translated_high_sig_payload source). }
    rewrite Hvalue. now rewrite firstn_all2 by (rewrite Hlength; apply Nat.le_refl). }
  destruct (scalar_sail_board_sig_version_store_route_append_focused 0x80000000 after_walk [] value
    ltac:(constructor) ltac:(constructor)) as (Hroute & Htrace).
  rewrite Htxn in Hroute.
  assert (Hsuffix : bus_txns_step (bus_route_step board (MasterHart 0))
    (walk_high ++ [txn_high]) written after_walk)
    by (eapply bus_txns_step_append; [exact Hwalk_high | exact Hroute]).
  exact (scalar_exact_board_clint_translated_accepted_first_store cs priv tlb va W8 4
    second walk_low pa_low tlb_mid sys sys_walk after_walk (walk_high ++ [txn_high]) (StoreOk [] tlb') source
    Hva Hactive Hplan Hlow Hwalk_low Hwidth_low Hwindow_low Haccept_low Hallow_low Hsource_second Hsuffix).
Qed.

Theorem sail_clint_translated_high_sig_store_pmp_denied
    va (source : word64) cs priv sys pre translated ai ttrans tpage :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let allowed := pmp_check (csr_pmp cs) eff pa W4 AccStore in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  allowed = false ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tpage ->
  exists trace,
    sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) 4
      (scalar_virtual_store_piece 8 (scalar_store_payload W8 source) 4 4)
      (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros mem eff allowed ctx Hallow Hpriv Hgva Hregions Hpmp Hlegal Htranslate Hpage.
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa (translated, mem) tpage Hpage) as Haddr.
  assert (Hfaultaddr : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
  rewrite Hfaultaddr in Haddr.
  assert (Halign : is_aligned pa W4 = true) by reflexivity.
  assert (Hpma : pma_check_range cfg pa 4 AccStore false false = Some pma_mmio_attrs)
    by (vm_compute; reflexivity).
  assert (Hpma_run : scalar_data_pma_allows translated true pa 4).
  { destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 translated true pa 4
      ltac:(split; [reflexivity | apply Z.le_refl]) Hregions ltac:(split; [reflexivity | apply Z.lt_le_incl; reflexivity])) as (tpma & Hrun).
    exists tpma.
    change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
      pa 4 AccStore false false = Some pma_mmio_attrs) in Hpma.
    cbv beta iota zeta in Hrun. now rewrite Hpma in Hrun. }
  destruct (sail_aligned_store_pmp_denied_from_board board (sys_rom sys) (sys_ram sys)
    cs translated eff pa W4 Halign Hpma_run Hpmp Hlegal Hallow) as (tea & Hea).
  fold mem in Hea. rewrite <- Hpriv in Hea.
  assert (Hcontext : Sail.mem_exception_context (ST.E_SAMO_Access_Fault tt) va ai = ctx)
    by exact (scalar_fault_mem_context false false va ai Hgva).
  assert (Htrap : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) va ai)
    (translated, mem) (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated))
    (translated, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, sail_priv_reg, sail_pc.
    rewrite Hcontext. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap as [ttrap Htrap].
  exists (ttrans ++ tea ++ tpage ++ ttrap).
  exact (sail_translate_and_write_scalar_announce_fault handle va pa pa 4
    (scalar_virtual_store_piece 8 (scalar_store_payload W8 source) 4 4) ai ST.PBMT_PMA tt (ST.E_SAMO_Access_Fault tt) va _
    (pre, mem) (translated, mem) (translated, mem) (translated, mem) (translated, mem)
    ttrans tea tpage ttrap Htranslate Hea Haddr Htrap).
Qed.

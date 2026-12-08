(** * A high-page translated CLINT word faults before or during its write *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan PCBridge ClockBridge
  ScalarAccessDataPmaAccess ScalarAccessAlignedStorePmpRun ScalarAccessFaultAddress
  ScalarAccessExecuteStore ScalarAccessVirtualWrite ScalarAccessWriteBytes
  ScalarAccessBoardExactPmaBareDeviceStore ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAlignedStorePhysical
  ScalarAccessBoardExactPmaClintTranslatedStoreValueFaultFragment.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Lemma scalar_clint_translated_high_word_payload (source : word64) :
  scalar_virtual_store_piece 8 (scalar_store_payload W8 source) 4 4 =
  scalar_store_payload W4 (le_bytes_to_word64 (firstn 4 (skipn 4 (word_to_le_bytes W8 source)))).
Proof.
  rewrite scalar_device_store_payload_w8.
  assert (Hword : scalar_virtual_store_piece 8 source 4 4 = bv_extract 32 32 source).
  { unfold scalar_virtual_store_piece.
    exact (scalar_write_subrange_extract 8 4 1 source ltac:(lia)). }
  rewrite Hword.
  pose proof (scalar_store_extract_byte_slice 4 4 0 source) as Hslice.
  change (bv_to_little_endian 4 8 (bv_unsigned (bv_extract 32 32 source)) =
    firstn 4 (skipn 4 (word_to_le_bytes W8 source))) in Hslice.
  rewrite <- Hslice. unfold le_bytes_to_word64.
  rewrite little_endian_to_bv_to_little_endian by lia.
  set (slice := bv_extract 32 32 source).
  pose proof (bv_unsigned_in_range 32 slice) as Hslice_range.
  change (0 <= bv_unsigned slice < 2 ^ 32) in Hslice_range.
  change (slice = bv_extract 0 32 (Z_to_bv 64 (bv_unsigned slice mod 2 ^ 32))).
  rewrite (Z.mod_small _ (2 ^ 32)) by exact Hslice_range.
  apply bv_eq. rewrite bv_extract_0_unsigned.
  change (bv_unsigned slice = (bv_unsigned slice mod 2 ^ 64) mod 2 ^ 32).
  rewrite (Z.mod_small _ (2 ^ 64)) by lia.
  symmetry. now apply Z.mod_small.
Qed.

Theorem sail_clint_translated_word_store_fault_fragment
    va pa (source : word64) cs priv sys pre translated ai ttrans tpage :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let allowed := pmp_check (csr_pmp cs) eff pa W4 AccStore in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  scalar_clint_window pa 4 ->
  is_aligned pa W4 = true ->
  (allowed = true -> scalar_clint_native_register_rejected pa W4) ->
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
    sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) 4 (scalar_store_payload W4 source)
      (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros mem eff allowed ctx Hwindow Halign Hreject Hpriv Hgva Hid Hregions Hpmp Hlegal Htranslate Hpage.
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa (translated, mem) tpage Hpage) as Haddr.
  assert (Hfaultaddr : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
  rewrite Hfaultaddr in Haddr.
  destruct allowed eqn:Hallow.
  - assert (Hrem : Z.rem (bv_unsigned pa) 4 = 0).
    { rewrite Z.rem_mod_nonneg.
      - unfold is_aligned in Halign. exact (bool_decide_eq_true_1 _ Halign).
      - pose proof (bv_unsigned_in_range 64 pa); lia.
      - lia. }
    destruct (scalar_exact_board_clint_native_window_checked_store_device_fault pa W4 source
      cs priv sys translated (Hreject eq_refl) Hwindow Hrem Hid Hregions Hpmp Hlegal Hallow)
      as (tea & twrite & Hea & Hwrite).
    fold mem eff in Hea, Hwrite. rewrite <- Hpriv in Hea, Hwrite.
    exact (sail_clint_translated_store_value_fault_fragment board va pa pa va 4
      (scalar_store_payload W4 source) ai pre translated translated mem mem ttrans tea twrite tpage
      Hgva Htranslate Hea Hwrite Haddr).
  - assert (Hpma : pma_check_range cfg pa 4 AccStore false false = Some pma_mmio_attrs).
    { apply scalar_clint_window_pma; [lia|exact Hwindow|now right]. }
    assert (Hpma_run : scalar_data_pma_allows translated true pa 4).
    { destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 translated true pa 4
        ltac:(lia) Hregions ltac:(lia)) as (tpma & Hrun).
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
      (scalar_store_payload W4 source) ai ST.PBMT_PMA tt (ST.E_SAMO_Access_Fault tt) va _
      (pre, mem) (translated, mem) (translated, mem) (translated, mem) (translated, mem)
      ttrans tea tpage ttrap Htranslate Hea Haddr Htrap).
Qed.

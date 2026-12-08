(** * A generated CLINT high-word write after its own successful translation *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan RamChunks
  ClintEquiv_Profile SailIrqUpdate ScalarAccessExecuteStore ScalarAccessVirtualWrite
  ScalarAccessTranslateWrite BoardMmioTrace
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardExactPmaBareDeviceStoreWidth
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessDevice
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessPhysical
  ScalarAccessBoardExactPmaClintTranslatedWordStoreFaultFragment.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Lemma scalar_clint_translated_accepted_high_source_txn pa (source : word64) :
  let bytes := firstn 4 (skipn 4 (word_to_le_bytes W8 source)) in
  scalar_source_device_store_txn pa W4 (le_bytes_to_word64 bytes) =
    (BusStore pa W4 (le_bytes_to_word64 (firstn 4 bytes)), BusOk (Z_to_bv 64 0)).
Proof.
  intros bytes. unfold scalar_source_device_store_txn.
  assert (Hlen : length bytes = 4%nat).
  { unfold bytes. rewrite length_firstn, length_skipn, length_word_to_le_bytes. reflexivity. }
  rewrite bytes_word_roundtrip by exact Hlen.
  rewrite firstn_all2 by (rewrite Hlen; apply Nat.le_refl).
  reflexivity.
Qed.

Theorem sail_clint_translated_accepted_high_store_fragment
    va pa (source : word64) cs priv sys pre translated ai ttrans :
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let payload := le_bytes_to_word64 (firstn 4 (firstn 4 (skipn 4 (word_to_le_bytes W8 source)))) in
  let txn := (BusStore pa W4 payload, BusOk (Z_to_bv 64 0)) in
  scalar_clint_window pa 4 ->
  Z.rem (bv_unsigned pa) 4 = 0 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  R_clint_hart_zero (sys_clint sys) translated ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  exists written committed trace,
    sail_run handle
      (Sail.translate_and_write_value (ST.Virtaddr va) 4
        (scalar_virtual_store_piece 8 (scalar_store_payload W8 source) 4 4)
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Ok true) (written, mem) trace /\
    bus_route_step board (MasterHart 0) (fst txn) sys (snd txn) committed /\
    scalar_exact_board_timer_effect sys txn committed /\
    board_mmio_trace board [txn] = [txn] /\
    R_clint_hart_zero (sys_clint committed) written /\
    committed = BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint committed)
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys) /\
    (forall r, r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
      ST.register_lookup r written = ST.register_lookup r translated).
Proof.
  intros eff mem payload txn Hwindow Hrem Haccept Hallow Hpriv Hid Hregions Hpmp Hlegal Hclint Htranslate.
  unfold scalar_clint_native_register_rejected in Haccept.
  destruct (sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) W4)
    as [native |] eqn:Hdecode; [|contradiction].
  set (part := le_bytes_to_word64 (firstn 4 (skipn 4 (word_to_le_bytes W8 source)))).
  destruct (scalar_exact_board_clint_native_window_store_device_with_frame pa W4 native
    part sys translated Hwindow Hdecode Hid Hclint)
    as (written & committed & tdevice & Hdevice & Hbus & Heffect & Htrace & Hrelated & Hsys & Hframe).
  destruct (scalar_exact_board_clint_native_window_checked_store_success pa W4 part
    cs priv sys translated written Hwindow Hrem Hid Hregions Hpmp Hlegal Hallow
    (ex_intro _ tdevice Hdevice)) as (tea & tchecked & Hea & Hchecked).
  assert (Htxn : scalar_source_device_store_txn pa W4 part = txn)
    by exact (scalar_clint_translated_accepted_high_source_txn pa source).
  rewrite Htxn in Hbus, Heffect, Htrace.
  fold mem eff in Hea, Hchecked. rewrite <- Hpriv in Hea, Hchecked.
  exists written, committed, (ttrans ++ tea ++ tchecked).
  split.
  - rewrite scalar_clint_translated_high_word_payload. fold part.
    exact (sail_translate_and_write_scalar_ram handle va pa 4 (scalar_store_payload W4 part) ai
      ST.PBMT_PMA tt (pre, mem) (translated, mem) (written, mem) ttrans tea tchecked Htranslate Hea Hchecked).
  - exact (conj Hbus (conj Heffect (conj Htrace (conj Hrelated (conj Hsys Hframe))))).
Qed.

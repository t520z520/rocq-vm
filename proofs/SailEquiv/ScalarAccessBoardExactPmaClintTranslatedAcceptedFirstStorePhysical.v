(** * The accepted low half of a paged split CLINT store *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan
  ClintEquiv_Profile ScalarAccessExecuteStore ScalarAccessVirtualWrite
  ScalarAccessBoardClintWordStoreRoute BoardMmioTrace
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardExactPmaBareDeviceStore ScalarAccessBoardExactPmaBareDeviceStoreWidth
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessDevice
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessPhysical.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Lemma scalar_clint_translated_accepted_low_word_payload (source : word64) :
  scalar_virtual_store_piece 8 (scalar_store_payload W8 source) 0 4 =
    scalar_store_payload W4 source.
Proof. rewrite scalar_device_store_payload_w8. reflexivity. Qed.

Lemma scalar_clint_translated_accepted_low_source_txn pa (source : word64) :
  scalar_source_device_store_txn pa W4 source =
    (BusStore pa W4 (le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes W8 source)))),
      BusOk (Z_to_bv 64 0)).
Proof. reflexivity. Qed.

Theorem scalar_exact_board_clint_translated_accepted_low_store_physical
    pa (source : word64) cs priv sys translated :
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let txn := scalar_source_device_store_txn pa W4 source in
  bv_unsigned pa = 0x0200BFFC ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  R_clint_hart_zero (sys_clint sys) translated ->
  exists written sys' tea twrite,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 4 (pmp_sail_priv eff)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (translated, mem) (Values.Ok tt) (translated, mem) tea /\
    sail_run handle
      (Sail.checked_mem_write (ST.Physaddr pa) 4
        (scalar_virtual_store_piece 8 (scalar_store_payload W8 source) 0 4)
        (ST.Store ST.Data) ST.PBMT_PMA (pmp_sail_priv eff) tt false false false)
      (translated, mem) (Values.Ok true) (written, mem) twrite /\
    bus_route_step board (MasterHart 0) (fst txn) sys (snd txn) sys' /\
    scalar_exact_board_timer_effect sys txn sys' /\
    board_mmio_trace board [txn] = [txn] /\
    R_clint_hart_zero (sys_clint sys') written /\
    sys' = BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys')
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys).
Proof.
  intros eff mem txn Hpa Hallow Hhart Hregions Hpmp Hlegal Hclint.
  assert (Hwindow : scalar_clint_window pa 4)
    by (unfold scalar_clint_window; rewrite Hpa; lia).
  assert (Halign : Z.rem (bv_unsigned pa) 4 = 0) by now rewrite Hpa.
  assert (Hdecode : exists native,
    sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) W4 = Some native).
  { rewrite Hpa. eexists. reflexivity. }
  destruct Hdecode as (native & Hdecode).
  destruct (scalar_exact_board_clint_native_window_store_device_with_frame pa W4 native
    source sys translated Hwindow Hdecode Hhart Hclint)
    as (written & sys' & tdevice & Hdevice & Hbus & Heffect & Htrace & Hrelated & Hsys & _).
  destruct (scalar_exact_board_clint_native_window_checked_store_success pa W4 source
    cs priv sys translated written Hwindow Halign Hhart Hregions Hpmp Hlegal Hallow
    (ex_intro _ tdevice Hdevice)) as (tea & tchecked & Hea & Hchecked).
  exists written, sys', tea, tchecked.
  split; [exact Hea|]. split.
  - now rewrite scalar_clint_translated_accepted_low_word_payload.
  - exact (conj Hbus (conj Heffect (conj Htrace (conj Hrelated Hsys)))).
Qed.

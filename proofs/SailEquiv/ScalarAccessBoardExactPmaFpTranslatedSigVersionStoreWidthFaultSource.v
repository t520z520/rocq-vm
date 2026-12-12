(** * Source FSD width rejection at the translated SIG version register *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome ScalarAccessSourceFpStoreFault
  ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultSource
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaSigStoreDecode
  BoardMmioTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_sig_version_fsd_width_fault_source `{FloatOps}
    h initial after_fetch final irqs mtime rs src (imm : mword 12) raw fetch_txns walk
    tlb_fetch tlb_data ic :
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let source := read_freg h src in
  let value := le_bytes_to_word64 (word_to_le_bytes W8 source) in
  let txn := (BusStore scalar_board_sig_version_write_pa_focused W8 value, BusFault) in
  let buffered := set_sbuf (set_icache (set_tlb h tlb_data) ic) [] in
  let trapped := apply_trap buffered false (exception_code ExcStoreAccessFault) va in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_sbuf h = [] ->
  fp_enabled (hart_csr h) = true ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk 4 raw (Some (I_FStore Fp64 rs src (sext64 imm))) tlb_fetch ic) ->
  is_aligned va W8 = true ->
  translate_addr_direct cfg (hart_csr h) tlb_fetch (hart_priv h) AccStore va walk
    (TransOk scalar_board_sig_version_write_pa_focused tlb_data) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram after_fetch) (sys_ram after_fetch) ->
  scalar_source_single_hart after_fetch ->
  pmp_check (csr_pmp (hart_csr h))
    (effective_priv (hart_csr h) (hart_priv h) AccStore)
    scalar_board_sig_version_write_pa_focused W8 AccStore = true ->
  bus_txns_step bus fetch_txns initial after_fetch ->
  bus_txns_step bus (scalar_drain_txns (hart_sbuf trapped)) after_fetch final ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h initial
    (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) va)
      ((fetch_txns ++ (walk ++ [txn])) ++ scalar_drain_txns (hart_sbuf trapped)))
    (set_sbuf trapped []) final /\
  bus_txns_step bus (walk ++ [txn]) after_fetch after_fetch /\
  board_mmio_trace board (walk ++ [txn]) =
    [(BusStore scalar_board_sig_version_write_pa_focused W8
        (mmio_store_word W8 value), BusFault)].
Proof.
  intros va source value txn buffered trapped Hwait Hnone Hempty Hfp Hfetch
    Halign Htranslate Hwalk Hsingle Hallow Hfetch_bus Hdrain.
  assert (Hrange : range_contains sail_sig_base sail_sig_size
      scalar_board_sig_version_write_pa_focused W8 = true) by reflexivity.
  assert (Hreject : scalar_sig_native_store_target
      scalar_board_sig_version_write_pa_focused W8 = ScalarSigRejected).
  { vm_compute. reflexivity. }
  pose proof (scalar_exact_board_translated_aligned_sig_store_device_fault_source
    va scalar_board_sig_version_write_pa_focused W8 source (hart_csr h)
    (hart_priv h) tlb_fetch tlb_data walk after_fetch
    Halign Hrange Htranslate Hwalk Hsingle Hreject) as Hsource.
  cbv zeta in Hsource.
  rewrite Hallow in Hsource.
  destruct Hsource as (Hstore & Hdata_bus & Hprojection).
  pose proof (scalar_source_fp_store_fault_from_served_data
    cfg irqs mtime bus h initial after_fetch after_fetch final
    Fp64 rs src (sext64 imm) raw tlb_fetch ic tlb_data [] fetch_txns
    (walk ++ [txn]) ExcStoreAccessFault va
    Hwait Hnone Hempty Hfp Hfetch Hstore Hfetch_bus Hdata_bus Hdrain) as Hmacro.
  split; [exact Hmacro|]. split; [exact Hdata_bus|]. exact Hprojection.
Qed.

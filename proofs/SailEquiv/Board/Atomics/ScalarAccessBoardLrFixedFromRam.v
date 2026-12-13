(** * Concrete Bare LR.D fetch adapter from the instruction word in RAM *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  SailPhysicalBus SailScalarPhysicalBus BareFetch RamChunks IrqEquivTimerProfile
  HartStateEquiv FenceEquiv ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardTranslationProfile ScalarAccessBoardControls
  ScalarAccessBoardBareFetch ScalarAccessBoardLrMacro ScalarAccessLrFixedDecode
  ScalarAccessLrEncoding ScalarAccessPaging ScalarPagingProfilePreservation
  SatpModePreservation Sv39EquivPmpScan
  ScalarAccessDirectTranslationCache ScalarAccessUpdateMip ScalarAccessBoardCachePostlude
  IrqEquivUpdateFull SailIrqUpdate ScalarAccessBoardSoftwareMip.

Import ListNotations.
Open Scope Z_scope.

(** This produces exactly the fetch/decode premise consumed by
    [scalar_sail_board_lr_w8_macro_from_fetch]. The execution of LOADRES
    remains a separate prepared premise of that macro. *)
Theorem scalar_sail_board_bare_lr_fixed_fetch ram_size h s rom ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let pc := hart_pc h in
  let raw := ram_word32 ram pc in
  let hi := bv_add_Z pc 2 in
  let tlb' := hart_tlb h in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pc (ram_half ram pc))
    hi (ram_half ram hi) in
  let fetch_bus := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (hi, W2)] in
  let source_insn := I_LR AW8 false false (Z_to_bv 5 12) (Z_to_bv 5 10) in
  let sail_insn := ST.LOADRES
    (false, false, ST.Regidx (Z_to_bv 5 10), 8, ST.Regidx (Z_to_bv 5 12)) in
  4 <= ram_size <= 0x80000000 ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  translation_active (hart_csr h) (hart_priv h) = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  raw = scalar_lr_d_x10_x12 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp (hart_csr h)) (hart_priv h) pc W4 AccFetch = true ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h fetch_bus
      (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      fetch_bus ram ram /\
    exists fetched trace decode_trace,
      sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
        (sampled, mkSailPhysicalMemory rom ram) (ST.F_Base raw)
        (fetched, mkSailPhysicalMemory rom ram) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg ->
        ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace.
Proof.
  intros board cfg pc raw hi tlb' ic fetch_bus source_insn sail_insn
    Hsize Hprofile Hsatp Hbare Halign Hraw Hrange Hpmp Hlegal.
  intros sampled Hsample Hcache Hcontrols Hmisa.
  assert (Hword : bv_extract 0 2 raw = Z_to_bv 2 3).
  { rewrite Hraw. apply bv_eq. vm_compute. reflexivity. }
  destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmte].
  destruct (scalar_sail_board_bare_fetch32 ram_size 0 h sampled rom ram
      ltac:(lia) Hsample
      (scalar_paging_registers_from_hart h sampled (hart_priv h)
        Hsample Hprofile Hsatp)
      Hbare Halign Hword Hrange Hpmp Hlegal Hpma Hhtif)
    as (Hsource_fetch & Hfetch_bus & tf & Hfetch).
  change (fetch_instr_direct cfg h fetch_bus
    (FetchOk 4 raw (decode32 raw) tlb' ic)) in Hsource_fetch.
  assert (Hsource_decode : decode32 raw = Some source_insn).
  { rewrite Hraw. exact scalar_lr_d_x10_x12_source_decode. }
  rewrite Hsource_decode in Hsource_fetch.
  split; [exact Hsource_fetch|]. split; [exact Hfetch_bus|].
  exists sampled, tf.
  destruct (sail_return_runs reject_effects sampled sail_insn) as (td & Hdecode).
  exists td.
  split; [exact Hfetch|]. split; [exact Hcache|]. split.
  - intros r _. reflexivity.
  - rewrite Hraw, scalar_lr_d_x10_x12_sail_decode.
    exact Hdecode.
Qed.

(** * Symbolic paged SC.D fetch/decode adapter from RAM *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  SailPhysicalBus SailScalarPhysicalBus RamChunks HartStateEquiv
  BareFetch
  ScalarAccessScEncoding ScalarAccessScSailDecode ScalarAccessDirectTranslationCache
  ScalarAccessBoardPagedFetchFromSource ScalarAccessBoardTranslationProfile
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan MemComposition
  IrqEquivTimerProfile.

Import ListNotations.
Open Scope Z_scope.

(** The concrete translated instruction fetch for symbolic SC.D operands.
    This is the fetch premise consumed by the clocked paged SC.D match/miss
    macros; STORECON execution remains in those macros. *)
Theorem scalar_sail_board_paged_sc_encoded_fetch_from_source ram_size h s rom ram
    pa tlb' walk (aq rl : bool) (rs1 rs2 rd : reg_id) :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let pc := hart_pc h in
  let raw := ram_word32 ram pa in
  let hi := bv_add_Z pa 2 in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pa (ram_half ram pa))
    hi (ram_half ram hi) in
  let fetch_bus := (walk ++ [ram_read_txn ram RFetch (pa, W2)]) ++
    [ram_read_txn ram RFetch (hi, W2)] in
  let source_insn := I_SC AW8 aq rl rd rs1 rs2 in
  let sail_insn := ST.STORECON
    (aq, rl, ST.Regidx rs2, ST.Regidx rs1, 8, ST.Regidx rd) in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  translation_active (hart_csr h) (hart_priv h) = true ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  raw = scalar_sc_d_word aq rl rs1 rs2 rd ->
  translate_addr_direct cfg (hart_csr h) (hart_tlb h) (hart_priv h)
    AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W4 = true ->
  pmp_check (csr_pmp (hart_csr h)) (hart_priv h) pa W4 AccFetch = true ->
  forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      fetch_bus ram ram /\
    exists fetched trace decode_trace,
      sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
        (sampled, mkSailPhysicalMemory rom ram) (ST.F_Base raw)
        (fetched, mkSailPhysicalMemory rom ram) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> ST.R_vector_64_option_TLB_Entry ST.tlb ->
        ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace.
Proof.
  intros board cfg pc raw hi ic fetch_bus source_insn sail_insn Hsize Hrel Hcache
    Hprofile Hsatp Hcontrols Hlegal Hactive Halign Hraw Htranslation Hwalk Hrange Hpmp.
  intros sampled Hsample Hsample_cache Hsample_controls Hmisa.
  assert (Hword : bv_extract 0 2 raw = Z_to_bv 2 3).
  { rewrite Hraw.
    rewrite <- (MemComposition.bv_extract_extract 0 2 0 7 32 _ ltac:(lia)).
    rewrite scalar_sc_d_opcode. apply bv_eq. reflexivity. }
  destruct (scalar_sail_board_paged_fetch32_from_source ram_size 0 h sampled rom ram
      pa tlb' walk Hsize Hsample Hsample_cache Hprofile Hsatp Hsample_controls
      Hlegal Hactive Halign Hword Htranslation Hwalk Hrange Hpmp)
    as (Hsource_fetch & Hfetch_bus & fetched & tf & Hfetch & _ & Hcache' & Hframe).
  change (fetch_instr_direct cfg h fetch_bus
    (FetchOk 4 raw (decode32 raw) tlb' ic)) in Hsource_fetch.
  assert (Hdecode : decode32 raw = Some source_insn).
  { rewrite Hraw. apply scalar_sc_d_decode. }
  rewrite Hdecode in Hsource_fetch.
  split; [exact Hsource_fetch|]. split; [exact Hfetch_bus|].
  destruct (SailPostlude.sail_return_runs reject_effects fetched sail_insn)
    as (td & Hdecode_sail).
  exists fetched, tf, td. split; [exact Hfetch|]. split; [exact Hcache'|].
  split; [exact Hframe|].
  rewrite Hraw, sail_decode_sc_d_symbolic. exact Hdecode_sail.
Qed.

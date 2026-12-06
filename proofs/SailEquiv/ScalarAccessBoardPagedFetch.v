(** * Direct paged word fetch on the concrete Sail board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv BareFetch
  RamChunks SailPhysicalBus SailScalarPhysicalBus ScalarAccessBoardFetchPermissions
  ScalarAccessBootPma ScalarAccessFetchHalfPermissions ScalarAccessPagedFetchDirect FenceEquiv
  DirectTlbInvariant Sv39EquivPmpScan.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_paged_fetch32_from_low ram_size hid h s s' rom ram pa tlb' pte t_translate :
  let bcfg := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg bcfg hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let pa_hi := bv_add_Z pa 2 in
  let word := ram_word32 ram pa in
  let ic1 := icache_insert_half (hart_icache h) pa (ram_half ram pa) in
  let ic2 := icache_insert_half ic1 pa_hi (ram_half ram pa_hi) in
  let txns := (pte ++ [ram_read_txn ram RFetch (pa, W2)]) ++ [ram_read_txn ram RFetch (pa_hi, W2)] in
  R_hart h s ->
  0 < ram_size <= 0x80000000 ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r s' = ST.register_lookup r s) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  translation_active cs priv = true ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_extract 0 2 word = Z_to_bv 2 3 ->
  tlb_slot_unique (hart_tlb h) ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc pte (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) pte ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) t_translate ->
  range_contains base size pa W4 = true ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 word (decode32 word) tlb' ic2) /\
  bus_txns_step (ram_bus_step base size) txns ram ram /\
  exists bytes_trace fetch_trace,
    sail_run handle (Sail.fetch_bytes pc pc 4) (s, mem)
      (ST.FetchBytes_Success (width := 4) word) (s', mem) bytes_trace /\
    sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Base word) (s', mem) fetch_trace.
Proof.
  intros bcfg cfg pc cs priv base size mem handle pa_hi word ic1 ic2 txns Hrel Hsize Hframe
    Htable Hactive Hpc Hword Hunique Hlow Hptw Htranslate Hrange Hlegal Hallow Hhtif.
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). lia. }
  assert (Hjson : pma_check_access sail_rva20s64_platform pa W4 AccFetch false false <> None).
  { apply ScalarAccessFetchHalfPermissions.scalar_configured_fetch_ram_allow.
    - reflexivity.
    - exact Hlo.
    - change (bv_unsigned pa + 4 <= 0x100000000). lia. }
  assert (Htable' : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s' =
    sail_rva20s64_pma_regions) by (rewrite Hframe by discriminate; exact Htable).
  destruct (scalar_sail_board_fetch_word_permissions ram_size hid cs priv pa s'
    Hsize Hvalid Hlo Hhi Hallow Hjson Htable') as (Hleft & Hright & region & Hregion & Hexec).
  pose proof (R_hart_frame_tlb _ _ _ Hrel Hframe) as Hrelated.
  assert (Hpmp : R_pmp cs s') by exact (R_hart_pmp h s' Hrelated).
  assert (Hhtif' : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s' = None)
    by (rewrite Hframe by discriminate; exact Hhtif).
  eapply scalar_paged_fetch32_direct_from_low with (region := region); try eassumption.
  - change (34340864 < bv_unsigned pa + 4). lia.
  - change (201326624 < bv_unsigned pa + 4). lia.
Qed.

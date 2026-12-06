(** * Bare base-instruction fetch from RAM on the concrete Sail board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  PCBridge ClockBridge BareFetch RamChunks SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardFetchPermissions ScalarAccessBootPma ScalarAccessFetchHalfPermissions
  ScalarAccessBareTranslation ScalarAccessPaging ScalarAccessPagedFetch ScalarAccessPagedFetchDirect
  Sv39EquivPmpScan.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_bare_fetch32 ram_size hid h s rom ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let high := bv_add_Z pc 2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let word := ram_word32 ram pc in
  let ic1 := icache_insert_half (hart_icache h) pc (ram_half ram pc) in
  let ic2 := icache_insert_half ic1 high (ram_half ram high) in
  let txns := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (high, W2)] in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  scalar_paging_registers cs priv s ->
  translation_active cs priv = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_extract 0 2 word = Z_to_bv 2 3 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp cs) priv pc W4 AccFetch = true ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 word (decode32 word) tlb ic2) /\
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) txns ram ram /\
  exists tr, sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Base word) (s, mem) tr.
Proof.
  intros board cfg pc high cs priv tlb mem handle word ic1 ic2 txns Hsize Hrel Hprofile Hbare
    Halign Hword Hrange Hpmp Hlegal Htable Hhtif.
  assert (Hbounds : 0x80000000 <= bv_unsigned pc /\ bv_unsigned pc + 4 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  assert (Hvalid : paddr_valid pc = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pc < 72057594037927936). lia. }
  assert (Hjson : pma_check_access sail_rva20s64_platform pc W4 AccFetch false false <> None).
  { apply ScalarAccessFetchHalfPermissions.scalar_configured_fetch_ram_allow;
      [reflexivity|exact Hlo|].
    change (bv_unsigned pc + 4 <= 0x100000000). lia. }
  destruct (scalar_sail_board_fetch_word_permissions ram_size hid cs priv pc s
    Hsize Hvalid Hlo Hhi Hpmp Hjson Htable) as (Hleft & Hright & region & Hregion & Hexec).
  destruct (scalar_fetch_word_range_halves _ _ pc Hvalid Hrange) as [Hrange_lo Hrange_hi].
  destruct (sail_scalar_translate_bare board cs priv pc (ST.InstructionFetch tt) s mem
    Hprofile Hbare eq_refl) as [t_translate Htranslate].
  assert (Hclint : bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned pc + 4) by (change (34340864 < bv_unsigned pc + 4); lia).
  assert (Hsig : bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned pc + 4) by (change (201326624 < bv_unsigned pc + 4); lia).
  destruct (sail_scalar_ifetch4_from_permissions board cs s rom ram pc priv region
    Halign Hrange (R_hart_pmp _ _ Hrel) Hlegal Hpmp Hregion Hexec Hhtif Hclint Hsig)
    as [t_read Hread].
  assert (Hlow : translate_addr_direct cfg cs tlb priv AccFetch pc [] (TransOk pc tlb))
    by (apply TransDirect_Bare; exact Hbare).
  assert (Hhigh : translate_addr_direct cfg cs tlb priv AccFetch high [] (TransOk high tlb))
    by (apply TransDirect_Bare; exact Hbare).
  destruct (scalar_paged_fetch32_agrees translate_addr_direct board cfg h s s rom ram pc tlb tlb
    [] [] ST.PBMT_PMA t_translate t_read (eq_sym (R_hart_pc _ _ Hrel))
    (R_hart_privilege _ _ Hrel) Halign Hword Hlow Hhigh Hleft Hright Hrange_lo Hrange_hi
    ltac:(constructor) ltac:(constructor) Htranslate Hread)
    as (Hsource & Hbus & t_bytes & t_fetch & Hbytes & Hfetch).
  split; [exact Hsource|]. split; [exact Hbus|]. now exists t_fetch.
Qed.

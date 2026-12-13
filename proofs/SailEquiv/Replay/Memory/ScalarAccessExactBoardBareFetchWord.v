(** * Exact instruction bytes for either bare RAM fetch geometry *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus SailRunDeterminism HartStateEquiv PmpEquiv BareFetch PCBridge ClockBridge
  ScalarAccessBoardExactPma ScalarAccessSplitFetchSlot16Trace ScalarAccessBoardSplitFetch
  ScalarAccessGeometry JumpAlignment RvcFetchPhysical2 ScalarAccessPmpSlot16Trace
  ScalarAccessPaging Sv39EquivPmpScan ScalarAccessExactBoardBareFetchSlot16Trace
  ScalarAccessExactBoardAlignedPhaseWitnesses.

Open Scope Z_scope.

Theorem sail_scalar_exact_board_split_bare_fetch_word
    ram_size cs priv s rom ram :
  let board := sail_rva20s64_board_config ram_size in
  let pc := PCBridge.sail_pc s in
  let high := bv_add_Z pc 2 in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup sail_priv_reg s = pmp_sail_priv priv ->
  scalar_paging_registers cs priv s ->
  translation_active cs priv = false ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 (ram_half ram pc) = Z_to_bv 2 3 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W2 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) high W2 = true ->
  pmp_check (csr_pmp cs) priv pc W2 AccFetch = true ->
  pmp_check (csr_pmp cs) priv high W2 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists trace, sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
    (s, mem) (ST.F_Base (ram_word32 ram pc)) (s, mem) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board pc high mem Hsize Hrel Hlegal Hpriv Hprofile Hbare Hrem Hc Hbase
    Hrange1 Hrange2 Hpmp1 Hpmp2 Htable Hhtif.
  destruct (RvcFetchPhysical2.mod4_two_low_bits pc Hrem) as (Halign1 & _).
  destruct (ScalarAccessBoardSplitFetch.scalar_split_fetch_half_alignment pc Hrem)
    as (_ & _ & Halign2).
  apply bool_decide_eq_true_1 in Halign2.
  change (bv_unsigned high mod 2 = 0) in Halign2.
  assert (Hrem2 : Z.rem (bv_unsigned high) 2 = 0).
  { rewrite Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 high); lia).
    exact Halign2. }
  destruct (sail_scalar_exact_board_half_bare_fetch_slot16_safe_run ram_size cs priv s rom ram pc pc
    Hsize Hrel Hlegal Hpriv Hprofile Hbare Halign1 Hrange1 Hpmp1 Htable Hhtif)
    as (tlo & Hlo & Hsafe_lo).
  destruct (sail_scalar_exact_board_half_bare_fetch_slot16_safe_run ram_size cs priv s rom ram pc high
    Hsize Hrel Hlegal Hpriv Hprofile Hbare Hrem2 Hrange2 Hpmp2 Htable Hhtif)
    as (thi & Hhi & Hsafe_hi).
  unfold high in Hhi. rewrite <- sail_scalar_address_offset in Hhi.
  destruct (sail_scalar_fetch_halfword_base_from_safe_halves board mem s s s (ram_half ram pc)
    (ST.FetchBytes_Success (width := 2) (ram_half ram high)) tlo thi
    Hrem Hc Hbase eq_refl Hlo Hhi Hsafe_lo Hsafe_hi) as (expected & Hexpected & Hsafe).
  exists expected. exact (conj Hexpected Hsafe).
Qed.

Theorem sail_scalar_exact_board_bare_fetch_word ram_size cs priv s rom ram :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  ST.register_lookup sail_priv_reg s = pmp_sail_priv priv ->
  scalar_exact_board_bare_ram_fetch_domain ram_size cs priv s ram ->
  exists trace, sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
    (s, mem) (ST.F_Base (ram_word32 ram (sail_pc s))) (s, mem) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board mem Hpriv (Hsize & Hrel & Hlegal & Hpaging & Hbare & Htable & Hhtif & Hgeom).
  destruct Hgeom as [(Halign & Hbase & Hrange & Hpmp) |
    (Halign & Hc & Hbase & Hlow & Hhigh & Hlowpmp & Hhighpmp)].
  - exact (sail_scalar_exact_board_aligned_bare_fetch_slot16_safe_run ram_size cs priv s rom ram
      Hsize Hrel Hlegal Hpriv Hpaging Hbare Halign Hbase Hrange Hpmp Htable Hhtif).
  - exact (sail_scalar_exact_board_split_bare_fetch_word ram_size cs priv s rom ram
      Hsize Hrel Hlegal Hpriv Hpaging Hbare Halign Hc Hbase Hlow Hhigh Hlowpmp Hhighpmp Htable Hhtif).
Qed.

Corollary sail_scalar_exact_board_bare_fetch_actual_word ram_size cs priv s rom ram result final trace :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  ST.register_lookup sail_priv_reg s = pmp_sail_priv priv ->
  scalar_exact_board_bare_ram_fetch_domain ram_size cs priv s ram ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt) (s, mem) result final trace ->
  result = ST.F_Base (ram_word32 ram (sail_pc s)) /\ final = (s, mem) /\
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board mem Hpriv Hdomain Hactual.
  destruct (sail_scalar_exact_board_bare_fetch_word ram_size cs priv s rom ram Hpriv Hdomain)
    as (expected & Hrun & Hsafe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hrun) as (Hword & Hstate & ->).
  exact (conj Hword (conj Hstate Hsafe)).
Qed.

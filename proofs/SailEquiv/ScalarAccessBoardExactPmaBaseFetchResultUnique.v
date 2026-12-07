(** * Coherent served base fetches agree on the full source result *)
From Stdlib Require Import ZArith Lia.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary
  ScalarAccessBoardSourceFetchTotal ScalarAccessSourceFetchObservationDeterminism
  ScalarAccessBoardExactPmaKnownSourceFetchMatch.

Open Scope Z_scope.

Theorem scalar_exact_board_served_base_fetch_result_unique
    h ram first_txns first_raw first_tlb first_ic first_mem
    second_txns second_raw second_tlb second_ic second_mem :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct cfg h first_txns (FetchOk 4 first_raw (decode32 first_raw) first_tlb first_ic) ->
  bus_txns_step bus first_txns ram first_mem ->
  fetch_instr_direct cfg h second_txns (FetchOk 4 second_raw (decode32 second_raw) second_tlb second_ic) ->
  bus_txns_step bus second_txns ram second_mem ->
  FetchOk 4 first_raw (decode32 first_raw) first_tlb first_ic =
  FetchOk 4 second_raw (decode32 second_raw) second_tlb second_ic.
Proof.
  intros board cfg bus Hcache Hfirst Hfirst_bus Hsecond Hsecond_bus.
  assert (Hrange : forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains (vb_ram_base board) (vb_ram_size board) pa W2 = true).
  { intro pa. exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range 0x80000000 0 pa W2 ltac:(lia))). }
  pose proof (scalar_source_coherent_fetch_observation_deterministic cfg h
    (vb_ram_base board) (vb_ram_size board) ram first_txns second_txns _ _ first_mem second_mem
    Hrange Hcache Hfirst Hsecond Hfirst_bus Hsecond_bus) as Hresult.
  pose proof (scalar_source_coherent_base_fetch_cache_deterministic cfg h
    (vb_ram_base board) (vb_ram_size board) ram first_txns first_raw first_tlb first_ic
    second_txns second_raw second_tlb second_ic first_mem second_mem Hrange Hcache Hfirst Hsecond
    Hfirst_bus Hsecond_bus) as Hic.
  cbn [scalar_source_fetch_observation] in Hresult.
  injection Hresult as Hraw _ Htlb.
  now subst second_raw second_tlb second_ic.
Qed.

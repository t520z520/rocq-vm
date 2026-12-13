(** * Coherent instruction-cache endpoints for exact board fetch *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary
  ScalarAccessBoardSourceFetchTotal ScalarAccessSourceFetchObservationDeterminism.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_exact_board_half_fetch_cache_frame ram_size cs tlb ic priv va
    ram txns lo tlb' ic' suffix final :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  0 < ram_size <= 0x80000000 ->
  icache_byte_matches_ram ram ic ->
  fetch_half_using translate_addr_direct cfg cs tlb ic priv va txns (HalfOk lo tlb' ic') ->
  bus_txns_step bus (txns ++ suffix) ram final ->
  icache_byte_matches_ram ram ic' /\ bus_txns_step bus suffix ram final.
Proof.
  intros board cfg bus Hsize Hcoh Hfetch Hbus.
  assert (Hrange : forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
      range_contains (vb_ram_base board) (vb_ram_size board) pa W2 = true).
  { intro pa. exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range ram_size 0 pa W2 Hsize)). }
  destruct (ScalarAccessSourceFetchObservationDeterminism.scalar_source_half_observation_from_ram
    cfg cs tlb ic priv va (vb_ram_base board) (vb_ram_size board) ram
    txns (HalfOk lo tlb' ic') suffix final Hrange Hcoh Hfetch Hbus)
    as (_ & _ & _ & _ & _ & Hcoh' & Hsuffix).
  exact (conj Hcoh' Hsuffix).
Qed.

Theorem scalar_exact_board_successful_fetch_preserves_cache ram_size h ram txns len raw decoded tlb' ic' final :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  0 < ram_size <= 0x80000000 ->
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct cfg h txns (FetchOk len raw decoded tlb' ic') ->
  bus_txns_step bus txns ram final ->
  icache_byte_matches_ram ram ic' /\ final = ram.
Proof.
  intros board cfg bus Hsize Hcoh Hfetch Hbus.
  split; [|exact (scalar_source_fetch_ram_preserved cfg h
    (vb_ram_base board) (vb_ram_size board) txns _ ram final Hfetch Hbus)].
  inversion Hfetch; subst.
  - match goal with
    | Hhalf : fetch_half_using _ _ _ _ _ _ _ ?t (HalfOk _ _ _),
      Hram : bus_txns_step _ ?t _ _ |- _ =>
        rewrite <- (app_nil_r t) in Hram;
        exact (proj1 (scalar_exact_board_half_fetch_cache_frame ram_size _ _ _ _ _
          ram t _ _ _ [] final Hsize Hcoh Hhalf Hram))
    end.
  - match goal with
    | Hlo : fetch_half_using _ _ _ _ (hart_icache _) _ _ ?tlo (HalfOk _ _ _),
      Hhi : fetch_half_using _ _ _ _ _ _ _ ?thi (HalfOk _ _ _),
      Hram : bus_txns_step _ (?tlo ++ ?thi) _ _ |- _ =>
        destruct (scalar_exact_board_half_fetch_cache_frame ram_size _ _ _ _ _
          ram tlo _ _ _ thi final Hsize Hcoh Hlo Hram) as [Hlo_cache Hhi_bus];
        rewrite <- (app_nil_r thi) in Hhi_bus;
        exact (proj1 (scalar_exact_board_half_fetch_cache_frame ram_size _ _ _ _ _
          ram thi _ _ _ [] final Hsize Hlo_cache Hhi Hhi_bus))
    end.
Qed.

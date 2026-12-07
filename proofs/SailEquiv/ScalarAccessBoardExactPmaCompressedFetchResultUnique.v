(** * Coherent served compressed fetches agree on their full source result *)
From Stdlib Require Import List ZArith Lia Program.Equality.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary
  ScalarAccessBoardSourceFetchTotal ScalarAccessSourceFetchObservationDeterminism
  ScalarAccessBoardExactPmaKnownSourceFetchMatch.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_served_compressed_fetch_result_unique
    h ram first_txns first_half first_tlb first_ic first_mem
    second_txns second_half second_tlb second_ic second_mem :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct cfg h first_txns (FetchOk 2 (zext32 first_half) (decode16 first_half) first_tlb first_ic) ->
  bus_txns_step bus first_txns ram first_mem ->
  fetch_instr_direct cfg h second_txns (FetchOk 2 (zext32 second_half) (decode16 second_half) second_tlb second_ic) ->
  bus_txns_step bus second_txns ram second_mem ->
  FetchOk 2 (zext32 first_half) (decode16 first_half) first_tlb first_ic =
  FetchOk 2 (zext32 second_half) (decode16 second_half) second_tlb second_ic.
Proof.
  intros board cfg bus Hcache Hfirst Hfirst_bus Hsecond Hsecond_bus.
  assert (Hrange : forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains (vb_ram_base board) (vb_ram_size board) pa W2 = true).
  { intro pa. exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range 0x80000000 0 pa W2 ltac:(lia))). }
  assert (Hic : first_ic = second_ic).
  { dependent destruction Hfirst. dependent destruction Hsecond.
    lazymatch type of Hfirst_bus with
    | bus_txns_step _ ?first _ ?end1 =>
      lazymatch type of Hsecond_bus with
      | bus_txns_step _ ?second _ ?end2 =>
        match goal with
        | H1 : fetch_half_using _ _ _ _ _ _ _ first (HalfOk ?lo1 ?tlb1 first_ic),
          H2 : fetch_half_using _ _ _ _ _ _ _ second (HalfOk ?lo2 ?tlb2 second_ic) |- _ =>
          destruct (ScalarAccessBoardExactPmaKnownSourceFetchMatch.scalar_source_coherent_successful_half_fetch_deterministic
            cfg (hart_csr h) (hart_tlb h) (hart_icache h) (hart_priv h) (hart_pc h)
            (vb_ram_base board) (vb_ram_size board) ram first lo1 tlb1 first_ic second lo2 tlb2 second_ic
            [] [] end1 end2 Hrange Hcache H1 H2
            ltac:(now rewrite app_nil_r) ltac:(now rewrite app_nil_r)) as (_ & _ & Hsame & _);
          exact Hsame
        end
      end
    end. }
  pose proof (scalar_source_coherent_fetch_observation_deterministic cfg h
    (vb_ram_base board) (vb_ram_size board) ram first_txns second_txns _ _ first_mem second_mem
    Hrange Hcache Hfirst Hsecond Hfirst_bus Hsecond_bus) as Hresult.
  cbn [scalar_source_fetch_observation] in Hresult.
  injection Hresult as Hraw Hdecoded Htlb.
  assert (Hword : zext32 first_half = zext32 second_half) by (apply bv_eq; exact Hraw).
  now rewrite Hword, Hdecoded, Htlb, Hic.
Qed.

(** * Recover a matching sampled Sail fetch from an already served compressed source fetch *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge ClockBridge IrqEquivUpdateFull
  ICacheBoundary ScalarAccessSourceFetchObservationDeterminism ScalarAccessSourceRamTrace
  ScalarAccessBoardSourceFetchTotal ScalarAccessBoardFetchReplay ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaBoundary ScalarPagingProfilePreservation
  SatpModePreservation Sv39EquivPmpScan ScalarAccessSourceFetchICacheDeterminism.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_sampled_compressed_fetch_matches_known_source
    sys h s source_txns (half : word16) tlb ic before_end :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let ram := sys_ram sys in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  is_aligned (hart_pc h) W2 = true ->
  fetch_instr_direct cfg h source_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
  bus_txns_step bus source_txns ram before_end ->
  before_end = ram /\
  exists matched_txns fetched trace,
    Forall scalar_ram_load_store_success matched_txns /\
    scalar_exact_board_fetch_match h sampled (sys_rom sys) ram matched_txns
      (FetchOk 2 (zext32 half) (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched trace.
Proof.
  intros board cfg ram bus sampled Hboundary Hpaging Hsatp Hlegal Hcache Haligned Hsource Hbus.
  destruct (scalar_exact_board_sampled_fetch_matches_source sys h s source_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb ic) before_end
    Hboundary Hpaging Hsatp Hlegal Hcache Haligned Hsource Hbus)
    as (Hram & matched_txns & paired & result & matched_tlb & fetched & trace &
      Hobservation & Hsafe & Hmatched).
  split; [exact Hram|].
  destruct paired as [len raw' decoded' paired_tlb paired_ic|exc va fault_tlb];
    cbn [scalar_source_fetch_observation] in Hobservation; [|discriminate].
  injection Hobservation as Hlen Hraw Hdecoded Htlb.
  subst len raw' decoded' paired_tlb.
  pose proof Hmatched as (Hpaired & Hmatched_bus & Hagree & _).
  assert (Hrange : forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains (vb_ram_base board) (vb_ram_size board) pa W2 = true).
  { intro pa. exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
      0x80000000 0 pa W2 ltac:(lia))). }
  pose proof (scalar_source_coherent_compressed_fetch_icache_deterministic
    cfg h (vb_ram_base board) (vb_ram_size board) ram
    source_txns (zext32 half) (decode16 half) tlb ic
    matched_txns (zext32 half) (decode16 half) tlb paired_ic before_end ram
    Hrange Hcache Hsource Hpaired Hbus Hmatched_bus) as Hic.
  subst paired_ic.
  assert (Hresult : result = ST.F_RVC half /\ matched_tlb = tlb).
  { inversion Hagree as [lo other_tlb other_ic Htlb' Hsource' Hresult' | |].
    assert (Hword : lo = half).
    { apply bv_eq.
      change (bv_unsigned (zext32 lo) = bv_unsigned (zext32 half)) in Hsource'.
      unfold zext32 in Hsource'.
      now rewrite !bv_zero_extend_unsigned in Hsource' by lia. }
    subst lo. split; reflexivity. }
  destruct Hresult as [-> ->].
  exists matched_txns, fetched, trace. exact (conj Hsafe Hmatched).
Qed.

(** Keep the caller's served source schedule in the match. The generated
    fetch witnesses the same outcome, independent of which coherent source
    reads were served from the cache. *)
Corollary scalar_exact_board_sampled_compressed_fetch_match_known_schedule
    sys h s source_txns (half : word16) tlb ic before_end :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let ram := sys_ram sys in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  is_aligned (hart_pc h) W2 = true ->
  fetch_instr_direct cfg h source_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
  bus_txns_step bus source_txns ram before_end ->
  before_end = ram /\
  exists fetched trace,
    Forall scalar_ram_load_store_success source_txns /\
    scalar_exact_board_fetch_match h sampled (sys_rom sys) ram source_txns
      (FetchOk 2 (zext32 half) (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched trace.
Proof.
  intros board cfg ram bus sampled Hboundary Hpaging Hsatp Hlegal Hcache Haligned Hsource Hbus.
  destruct (scalar_exact_board_sampled_compressed_fetch_matches_known_source
    sys h s source_txns half tlb ic before_end
    Hboundary Hpaging Hsatp Hlegal Hcache Haligned Hsource Hbus)
    as (Hram & matched_txns & fetched & trace & _ & Hmatch).
  split; [exact Hram|]. subst before_end.
  destruct Hmatch as (_ & _ & Hactual).
  exists fetched, trace. split.
  - exact (scalar_exact_board_fetch_trace_success h ram source_txns _ Hsource Hbus).
  - exact (conj Hsource (conj Hbus Hactual)).
Qed.

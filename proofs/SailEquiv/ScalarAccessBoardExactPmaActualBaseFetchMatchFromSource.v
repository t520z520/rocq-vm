(** Adapter: recover the concrete Sail fetch once, then replace the source
    witness's first two matcher fields with any equivalent RAM-routed source
    fetch. This removes a higher-order actual-fetch matcher callback. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaActualBaseFetchMatchLean.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarPagingProfilePreservation.
From RocqVMProofs.SailEquiv Require Import SatpModePreservation.
From RocqVMProofs.SailEquiv Require Import Sv39EquivPmpScan.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceFetchObservationDeterminism.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceFetchICacheDeterminism.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSourceFetchTotal.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchTotal.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.

Section ActualBaseFetchMatchFromSource.
Context `{FloatOps}.

Theorem scalar_exact_board_actual_base_fetch_match_from_source
    sys h s raw fetched t_fetch txns source_decoded source_tlb source_ic :
  let ram := sys_ram sys in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  is_aligned (hart_pc h) W2 = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
    (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  fetch_instr_direct cfg h txns
    (FetchOk 4 raw source_decoded source_tlb source_ic) ->
  bus_txns_step ram_bus txns ram ram ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) ram txns
    (FetchOk 4 raw (decode32 raw) source_tlb source_ic)
    (ST.F_Base raw) source_tlb fetched t_fetch.
Proof.
  intros ram sampled mem Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned
    Hactual Hsource Hbus.
  destruct (scalar_exact_board_actual_base_fetch_match_lean sys h s raw fetched t_fetch
      Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hactual)
    as (txns0 & tlb0 & ic0 & Hmatch0 & Hram0 & Hcoherent0).
  destruct Hmatch0 as (Hsource0 & Hbus0 & Hagree0 & Hrun & Hhart & Hcache & Hframe).
  assert (Hrange : forall pa,
      pma_check_access cfg pa W2 AccFetch false false <> None ->
      range_contains 0x80000000 0x80000000 pa W2 = true).
  { intro pa. exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
      0x80000000 0 pa W2 ltac:(lia))). }
  pose proof (scalar_source_coherent_fetch_observation_deterministic cfg h
      0x80000000 0x80000000 ram txns0 txns
      (FetchOk 4 raw (decode32 raw) tlb0 ic0)
      (FetchOk 4 raw source_decoded source_tlb source_ic) ram ram
      Hrange Hcoherent Hsource0 Hsource Hbus0 Hbus) as Hobs.
  cbn [scalar_source_fetch_observation] in Hobs.
  assert (Hdecode : source_decoded = decode32 raw) by congruence.
  assert (Htlb : source_tlb = tlb0) by congruence.
  subst source_tlb source_decoded.
  assert (Hic : ic0 = source_ic).
  { eapply scalar_source_coherent_base_fetch_icache_deterministic;
      [exact Hrange|exact Hcoherent|exact Hsource0|exact Hsource|exact Hbus0|exact Hbus]. }
  subst source_ic.
  exact (conj Hsource (conj Hbus (conj Hagree0
      (conj Hrun (conj Hhart (conj Hcache Hframe)))))).
Qed.

End ActualBaseFetchMatchFromSource.

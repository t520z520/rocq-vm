(** * Pair any routed source fetch from a coherent cache with actual Sail fetch *)
From Stdlib Require Import List ZArith Lia.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv FenceEquiv JumpAlignment
  SailPhysicalBus SailScalarPhysicalBus ICacheBoundary ScalarAccessSourceRamTrace
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessBoardSourceFetchTotal ScalarAccessBoardFetchTotal ScalarAccessBoardFetchReplay
  ScalarAccessSourceFetchObservationDeterminism
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan.

Open Scope Z_scope.

Theorem scalar_sail_board_reflects_coherent_fetch hid h s rom ram source_txns source_result source_ram :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board hid in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  is_aligned (hart_pc h) W2 = true ->
  sail_misa_c_enabled s ->
  fetch_instr_direct cfg h source_txns source_result ->
  bus_txns_step bus source_txns ram source_ram ->
  exists canonical result tlb fetched trace,
    scalar_source_fetch_observation source_result = scalar_source_fetch_observation canonical /\
    source_ram = ram /\
    scalar_board_fetch_agrees tlb canonical result /\
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) result (fetched, mem) trace /\
    R_hart (set_tlb h tlb) fetched /\
    R_scalar_direct_translation_cache tlb fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg bus mem Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Hcoh Halign HC Hsource Hbus.
  destruct (scalar_sail_board_coherent_fetch_total_callback hid h rom ram Hpaging Hsatp Hlegal Hcoh Halign)
    as (txns & canonical & result & tlb & _ & Hshape & Hreplay).
  destruct (Hreplay s Hrel Hcache Hcontrols HC)
    as (Hcanonical & Hcanonical_bus & fetched & trace & Hsail & Hhart & Htlb & Hframe).
  assert (Hrange : forall pa,
    pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains (vb_ram_base board) (vb_ram_size board) pa W2 = true).
  { intros pa Hallowed.
    exact (proj2 (proj1 (scalar_sail_board_fetch_pma_allows_iff 0x80000000 hid pa W2
      ltac:(lia)) Hallowed)). }
  pose proof (scalar_source_coherent_fetch_observation_deterministic cfg h
    (vb_ram_base board) (vb_ram_size board) ram source_txns txns source_result canonical
    source_ram ram Hrange Hcoh Hsource Hcanonical Hbus Hcanonical_bus) as Hagreement.
  pose proof (scalar_source_fetch_ram_preserved cfg h (vb_ram_base board) (vb_ram_size board)
    source_txns source_result ram source_ram Hsource Hbus) as Hram.
  exists canonical, result, tlb, fetched, trace.
  exact (conj Hagreement (conj Hram (conj Hshape (conj Hsail (conj Hhart (conj Htlb Hframe)))))).
Qed.

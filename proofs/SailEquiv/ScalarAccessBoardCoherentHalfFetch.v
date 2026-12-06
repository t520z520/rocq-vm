(** * Coherent direct source I-cache hits paired with the checked Sail fetch *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import BitOps.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus FenceEquiv BareFetch
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessBoardFetchPermissions ScalarAccessBoardHalfFetchFromSource
  ScalarAccessTranslatedAlignment ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan ICacheBoundary.

Import ListNotations.
Open Scope Z_scope.

(** The source uses its coherent halfword and emits only the translation
    trace. The same Sail RAM read witnesses either valid source choice. *)
Theorem scalar_sail_board_coherent_half_hit ram_size hid h s rom ram ic va pa tlb' walk hit :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va W2 = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W2 = true ->
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
  icache_byte_matches_ram ram ic ->
  icache_lookup_half ic pa = Some hit ->
  fetch_half_using translate_addr_direct cfg cs (hart_tlb h) ic priv va walk
    (HalfOk hit tlb' ic) /\
  hit = ram_half ram pa /\
  exists fetched trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch_bytes (hart_pc h) va 2)
      (s, mem) (ST.FetchBytes_Success (width := 2) hit) (fetched, mem) trace /\
    R_hart (set_tlb h tlb') fetched /\
    R_scalar_direct_translation_cache tlb' fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg cs priv mem Hsize Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Halign
    Htranslate Hwalk Hrange Hpmp Hcoherent Hhit.
  assert (Hequal : hit = ram_half ram pa).
  { eapply icache_byte_matches_ram_implies_half; eassumption. }
  destruct (scalar_sail_board_half_fetch_from_source ram_size hid h s rom ram ic va pa tlb' walk
    Hsize Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Halign Htranslate Hwalk Hrange Hpmp)
    as (Hmiss & _ & fetched & trace & Hrun & Hhart & Hcache' & Hframe).
  split.
  { eapply FetchHalf_ICacheHit with (pa := pa).
    - exact Htranslate.
    - exact Hpmp.
    - unfold range_contains in Hrange.
      change (bool_decide (0x80000000 <= bv_unsigned pa /\
        bv_unsigned pa + 2 <= 0x80000000 + ram_size) = true) in Hrange.
      apply bool_decide_eq_true_1 in Hrange as [Hlo Hhi].
      assert (Hpaddr : paddr_valid pa = true).
      { unfold paddr_valid. apply bool_decide_true.
        change (bv_unsigned pa < 72057594037927936). lia. }
      pose proof (ScalarAccessBoardFetchPermissions.scalar_board_ram_fetch_pma_allow ram_size hid pa 2 Hsize ltac:(lia)
        Hlo Hhi Hpaddr) as Hallow.
      change (pma_check_range cfg pa 2 AccFetch false false <> None).
      unfold cfg, board. rewrite Hallow. discriminate.
    - exact Hhit. }
  split; [exact Hequal|]. rewrite Hequal.
  exists fetched, trace. split; [exact Hrun|].
  split; [exact Hhart|]. now split.
Qed.

Lemma scalar_icache_coherent_subset ram old next :
  (forall pa b, next !! pa = Some b -> old !! pa = Some b) ->
  icache_byte_matches_ram ram old ->
  icache_byte_matches_ram ram next.
Proof.
  intros Hsubset Hcoherent pa b Hentry. apply Hcoherent. now apply Hsubset.
Qed.

Lemma scalar_icache_coherent_disjoint_write ram cache addr bytes :
  bv_unsigned addr + Z.of_nat (length bytes) < bv_modulus 64 ->
  (forall pa b, cache !! pa = Some b ->
    bv_unsigned pa < bv_unsigned addr \/
    bv_unsigned addr + Z.of_nat (length bytes) <= bv_unsigned pa) ->
  icache_byte_matches_ram ram cache ->
  icache_byte_matches_ram (mem_write_bytes ram addr bytes) cache.
Proof.
  intros Hbounded Hdisjoint Hcoherent pa b Hentry.
  unfold icache_byte_matches_ram in Hcoherent.
  change (b = default (Z_to_bv 8 0) (mem_write_bytes ram addr bytes !! pa)).
  etransitivity; [exact (Hcoherent pa b Hentry)|].
  refine (f_equal (default (Z_to_bv 8 0)) _).
  symmetry. exact (mem_write_bytes_frame ram addr bytes pa Hbounded (Hdisjoint pa b Hentry)).
Qed.

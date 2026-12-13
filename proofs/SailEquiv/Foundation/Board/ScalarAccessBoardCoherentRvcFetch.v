(** * Compressed direct fetch with a coherent source I-cache hit *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PCBridge ClockBridge
  SailFetchControl JumpAlignment FetchWordAgreement BareFetch RamChunks FenceEquiv
  ScalarAccessPmaRangeComposition RvcDecode RvcFetch RvcFetchPhysical2
  ScalarAccessBoardTranslationProfile ScalarAccessBoardHalfFetchFromSource ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan ICacheBoundary
  ScalarAccessFetchRvc ScalarAccessFetchAlignedRvc ScalarAccessBoardCoherentHalfFetch
  ScalarAccessTranslatedAlignment ScalarAccessFetchWordProtection ScalarAccessBoardFetchPermissions.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_rvc_fetch_from_coherent_hit ram_size hid h s rom ram pa tlb' walk lo :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let ic := hart_icache h in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  is_compressed lo = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) walk ram ram ->
  range_contains base size pa W2 = true ->
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
  icache_byte_matches_ram ram ic ->
  icache_lookup_half ic pa = Some lo ->
  fetch_instr_direct cfg h walk (FetchOk 2 (BitOps.zext32 lo) (decode16 lo) tlb' ic) /\
  exists fetched trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_RVC lo) (fetched, mem) trace /\
    R_hart (set_tlb h tlb') fetched /\
    R_scalar_direct_translation_cache tlb' fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv base size mem ic Hsize Hrel Hcache Hpaging Hsatp
    Hcontrols Hlegal Hrem Hc Hcomp Htranslate Hwalk Hrange Hpmp Hcoherent Hhit.
  destruct (RvcFetchPhysical2.mod4_two_low_bits pc Hrem) as (Hrem2 & _).
  assert (Hnonnegative : 0 <= bv_unsigned pc) by apply bv_unsigned_in_range.
  assert (Hmod : bv_unsigned pc mod 2 = 0)
    by (rewrite <- Z.rem_mod_nonneg by lia; exact Hrem2).
  assert (Hbit : bv_bit pc 0 = false).
  { unfold bv_bit. change (Z.testbit (bv_unsigned pc) 0 = false).
    rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 1 0) by lia.
    change (2 ^ 1) with 2. now rewrite Hmod. }
  assert (Halign : is_aligned pc W2 = true) by (unfold is_aligned; now apply bool_decide_true).
  destruct (scalar_sail_board_coherent_half_hit ram_size hid h s rom ram
    ic pc pa tlb' walk lo Hsize Hrel Hcache Hpaging Hsatp Hcontrols
    Hlegal Halign Htranslate Hwalk Hrange Hpmp Hcoherent Hhit)
    as (Hsrc & _ & fetched & tf & Hread & Hhart & Hcache' & Hframe).
  split; [econstructor; eassumption|].
  assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
  assert (Hc' : sail_misa_c_enabled fetched).
  { unfold sail_misa_c_enabled in *. now rewrite Hframe by discriminate. }
  assert (Hlo : bv_extract 0 2 lo <> Z_to_bv 2 3).
  { intro Hlow. unfold is_compressed in Hcomp. rewrite Hlow in Hcomp. discriminate. }
  destruct (sail_scalar_fetch_halfword_rvc board mem s fetched lo tf ltac:(now rewrite Hpc)
    Hc Hc' Hlo ltac:(now rewrite Hpc)) as (tr & Hrun).
  exists fetched, tr. split; [exact Hrun|]. split; [exact Hhart|]. now split.
Qed.

Theorem scalar_sail_board_aligned_rvc_fetch_from_coherent_hit ram_size hid h s rom ram pa tlb' walk lo :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let ic := hart_icache h in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  sail_misa_c_enabled s ->
  is_compressed lo = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) walk ram ram ->
  range_contains base size pa W4 = true ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  icache_byte_matches_ram ram ic ->
  icache_lookup_half ic pa = Some lo ->
  fetch_instr_direct cfg h walk (FetchOk 2 (BitOps.zext32 lo) (decode16 lo) tlb' ic) /\
  exists fetched trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_RVC lo) (fetched, mem) trace /\
    R_hart (set_tlb h tlb') fetched /\
    R_scalar_direct_translation_cache tlb' fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv base size mem ic Hsize Hrel Hcache Hpaging Hsatp
    Hcontrols Hlegal Hrem Hc Hcomp Htranslate Hwalk Hrange Hpmp Hcoherent Hhit.
  assert (Hnonnegative : 0 <= bv_unsigned pc) by apply bv_unsigned_in_range.
  assert (Hmod : bv_unsigned pc mod 4 = 0)
    by (rewrite <- Z.rem_mod_nonneg by lia; exact Hrem).
  assert (Hbit : bv_bit pc 0 = false).
  { unfold bv_bit. change (Z.testbit (bv_unsigned pc) 0 = false).
    rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 2 0) by lia.
    change (2 ^ 2) with 4. now rewrite Hmod. }
  assert (Halign : is_aligned pc W4 = true) by (unfold is_aligned; now apply bool_decide_true).
  assert (Hphys : is_aligned pa W4 = true).
  { eapply translate_addr_direct_success_preserves_alignment; eassumption. }
  assert (Hmodpa : bv_unsigned pa mod 4 = 0) by now apply bool_decide_eq_true_1 in Hphys.
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). lia. }
  assert (Hnowrap : bv_unsigned pa + 4 < bv_modulus 64).
  { change (bv_unsigned pa + 4 < 18446744073709551616). lia. }
  pose proof (proj1 (scalar_pmp_word_fetch_matches_halves (csr_pmp cs) priv pa Hmodpa Hnowrap))
    as Hpmp_eq.
  pose proof (ScalarAccessBoardFetchPermissions.scalar_board_ram_fetch_pma_allow
    ram_size hid pa 2 Hsize ltac:(lia) Hlo ltac:(lia) Hvalid) as Hallow.
  split.
  { apply Fetch_Compressed; [exact Hbit| |exact Hcomp].
    eapply FetchHalf_ICacheHit with (pa := pa).
    - exact Htranslate.
    - exact (eq_trans (eq_sym Hpmp_eq) Hpmp).
    - change (pma_check_range cfg pa 2 AccFetch false false <> None).
      unfold cfg, board. rewrite Hallow. discriminate.
    - exact Hhit. }
  pose proof (icache_byte_matches_ram_implies_half _ _ Hcoherent _ _ Hhit) as Heq.
  rewrite Heq in Hcomp |- *.
  exact (proj2 (proj2 (scalar_sail_board_aligned_rvc_fetch_from_source
    ram_size hid h s rom ram pa tlb' walk Hsize Hrel Hcache Hpaging Hsatp
    Hcontrols Hlegal Hrem Hc Hcomp Htranslate Hwalk Hrange Hpmp))).
Qed.

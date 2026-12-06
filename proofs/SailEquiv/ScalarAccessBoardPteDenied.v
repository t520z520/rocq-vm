(** * Concrete Sail-board PTE reads stopped by protection *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv PmpEquiv
  SailRun Sv39EquivWalkRun Sv39EquivWalkBody Sv39EquivPmpScan Sv39EquivPtePmp Sv39EquivProtection
  Sv39EquivPtePma Sv39EquivPteRead Sv39EquivCheckedPte ScalarAccessBootPma.

Open Scope Z_scope.

(** A source PMP denial is enough to stop Sail's generated PTE read before
    any page-table bus request. PMA may independently allow or deny the PA. *)
Theorem scalar_sail_board_pte_pmp_denied ram_size cs base va s ram level table :
  let pa := sv39_walk_pte_address va level table in
  0 < ram_size <= 0x80000000 ->
  base = 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    sail_rva20s64_pma_regions ->
  pmp_check (csr_pmp cs) PrivS pa W8 AccLoad = false ->
  exists tr,
    sail_run (registers_and_pte_reads base ram_size)
      (Sail.read_pte (ST.Physaddr pa) 8)
      (s, ram) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt))
      (s, ram) tr /\
    Sv39EquivWalkRun.ptw_read_txns base ram_size tr = [].
Proof.
  intros pa Hsize Hbase Hpmp Hlegal Hregions Hdeny.
  subst base.
  assert (Hregions_pte : R_pte_pma_regions sail_rva20s64_platform s).
  { unfold R_pte_pma_regions. rewrite Hregions.
    destruct scalar_configured_pma_regions_agree as [_ [_ Hpma]]. exact Hpma. }
  assert (Hprofile : sv39_pte_pmp_profile (csr_pmp cs) s pa).
  { apply sv39_pte_pmp_profile_from_csr; [exact Hpmp|].
    intros i _. exact (Hlegal i). }
  assert (Hprotection :
    sv39_pte_protection_denied sail_rva20s64_platform cs pa).
  { unfold sv39_pte_protection_denied. now left. }
  exact (sail_sv39_read_pte_protection_denied sail_rva20s64_platform cs
    0x80000000 ram_size va s ram level table
    Hregions_pte Hprofile Hprotection).
Qed.

(** The same generated fault and empty PTW trace follow from a pointwise PMA
    denial when the fixed JSON table reports no PTE-read permission. *)
Theorem scalar_sail_board_pte_pma_denied ram_size cs base va s ram level table :
  let pa := sv39_walk_pte_address va level table in
  0 < ram_size <= 0x80000000 ->
  base = 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    sail_rva20s64_pma_regions ->
  pma_check_access sail_rva20s64_platform pa W8 AccLoad false true = None ->
  exists tr,
    sail_run (registers_and_pte_reads base ram_size)
      (Sail.read_pte (ST.Physaddr pa) 8)
      (s, ram) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt))
      (s, ram) tr /\
    Sv39EquivWalkRun.ptw_read_txns base ram_size tr = [].
Proof.
  intros pa Hsize Hbase Hpmp Hlegal Hregions Hdeny.
  subst base.
  assert (Hregions_pte : R_pte_pma_regions sail_rva20s64_platform s).
  { unfold R_pte_pma_regions. rewrite Hregions.
    destruct scalar_configured_pma_regions_agree as [_ [_ Hpma]]. exact Hpma. }
  assert (Hprofile : sv39_pte_pmp_profile (csr_pmp cs) s pa).
  { apply sv39_pte_pmp_profile_from_csr; [exact Hpmp|].
    intros i _. exact (Hlegal i). }
  assert (Hprotection :
    sv39_pte_protection_denied sail_rva20s64_platform cs pa).
  { unfold sv39_pte_protection_denied. now right. }
  exact (sail_sv39_read_pte_protection_denied sail_rva20s64_platform cs
    0x80000000 ram_size va s ram level table
    Hregions_pte Hprofile Hprotection).
Qed.

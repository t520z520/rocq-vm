(** * Fetch permissions for the concrete Sail board and JSON Sail PMA table *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR PMP Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  ScalarAccessBoardRamPma ScalarAccessPmpSubrange BareFetch ScalarFetchPma
  ScalarAccessBootPma ScalarAccessSailPma.

Open Scope Z_scope.

Local Lemma scalar_board_ram_fetch_pma_allow ram_size hid (pa : paddr) width :
  0 < ram_size <= 0x80000000 ->
  0 < width ->
  0x80000000 <= bv_unsigned pa ->
  bv_unsigned pa + width <= 0x80000000 + ram_size ->
  paddr_valid pa = true ->
  pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    pa width AccFetch false false = Some pma_ram_attrs.
Proof.
  intros Hsize Hwidth Hlo Hhi Hvalid.
  unfold pma_check_range. rewrite Hvalid.
  rewrite scalar_sail_board_ram_pma_lookup by assumption.
  reflexivity.
Qed.

(** A W4 PMP grant at an aligned physical instruction address, together with
    board RAM geometry, provides both source W2 permissions. The Sail PMA
    selection is derived from the exact configured JSON PMA table in [s']. *)
Theorem scalar_sail_board_fetch_word_permissions ram_size hid cs priv
    (pa : paddr) s' :
  0 < ram_size <= 0x80000000 ->
  paddr_valid pa = true ->
  0x80000000 <= bv_unsigned pa ->
  bv_unsigned pa + 4 <= 0x80000000 + ram_size ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  pma_check_access sail_rva20s64_platform pa W4 AccFetch false false <> None ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s' =
    sail_rva20s64_pma_regions ->
  fetch_permission
    (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    cs priv pa /\
  fetch_permission
    (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    cs priv (bv_add_Z pa 2) /\
  exists region,
    Sail.matching_pma_region
      (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s')
      (ST.Physaddr pa) 4 = Some region /\
    ST.PMA_executable (ST.PMA_Region_attributes region) = true.
Proof.
  intros Hsize Hvalid Hlo Hhi Hpmp Hjsonpma Hstate.
  assert (Hbound : bv_unsigned pa + 4 < bv_modulus 64).
  { change (bv_unsigned pa + 4 < 18446744073709551616). pose proof (bv_unsigned_in_range 64 pa). lia. }
  destruct (pmp_fetch_word_allows_halves (csr_pmp cs) priv pa Hbound Hpmp)
    as [Hpmp_lo Hpmp_hi].
  assert (Hpa_hi : bv_unsigned (bv_add_Z pa 2) = bv_unsigned pa + 2).
  { rewrite bv_add_Z_unsigned, bv_wrap_small; [reflexivity |].
    pose proof (bv_unsigned_in_range 64 pa). lia. }
  assert (Hvalid_hi : paddr_valid (bv_add_Z pa 2) = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned (bv_add_Z pa 2) < 72057594037927936).
    rewrite Hpa_hi. change (72057594037927936 : Z) with (2 ^ 56). pose proof (bv_unsigned_in_range 64 pa). lia. }
  assert (Hpma_lo : pma_check_access
    (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    pa W2 AccFetch false false <> None).
  { unfold pma_check_access. change (pma_check_range
      (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
      pa 2 AccFetch false false <> None).
    rewrite (scalar_board_ram_fetch_pma_allow
      ram_size hid pa 2 Hsize ltac:(lia) Hlo ltac:(change (bv_unsigned pa + 2 <= 0x80000000 + ram_size); lia) Hvalid).
    discriminate. }
  assert (Hpma_hi : pma_check_access
    (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    (bv_add_Z pa 2) W2 AccFetch false false <> None).
  { unfold pma_check_access. change (pma_check_range
      (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
      (bv_add_Z pa 2) 2 AccFetch false false <> None).
    rewrite (scalar_board_ram_fetch_pma_allow
      ram_size hid (bv_add_Z pa 2) 2 Hsize ltac:(lia)
      ltac:(rewrite Hpa_hi; lia)
      ltac:(rewrite Hpa_hi; lia)
      Hvalid_hi). discriminate. }
  assert (Hregions : Forall2 R_scalar_fetch_pma_region
      (cfg_regions sail_rva20s64_platform) sail_rva20s64_pma_regions).
  { destruct scalar_configured_pma_regions_agree as [_ [Hfetch _]]. exact Hfetch. }
  destruct (sail_scalar_fetch4_pma_exec sail_rva20s64_platform sail_rva20s64_pma_regions
    pa Hregions Hvalid Hjsonpma) as [region [Hselected Hexec]].
  repeat split; try assumption.
  exists region. split; [now rewrite Hstate | exact Hexec].
Qed.

(** * Concrete Sail-board PMA support for one Sv39 PTE read *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.Machine Require Import Virt.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv PmpEquiv Sv39EquivPmpScan Sv39EquivPtePmp.
From RocqVMProofs.SailEquiv Require Import Sv39EquivPteRead.
From RocqVMProofs.SailEquiv Require Import Sv39EquivCheckedPte.
From RocqVMProofs.SailEquiv Require Import Sv39EquivWalkBody Sv39EquivProtection Sv39EquivPtePma
  ScalarAccessBoardDataPma ScalarAccessBoardRamPma ScalarAccessBootPma.

Open Scope Z_scope.

(** A W8 read whose address lies in configured board RAM is a paired checked
    PTE read for the actual board PMA configuration. The protected-read trace
    is reused verbatim; only its PMA configuration witness changes. *)
Theorem scalar_sail_board_paired_pte_read ram_size hid cs base va s ram level table :
  let pa := sv39_walk_pte_address va level table in
  0 < ram_size <= 0x80000000 ->
  base = 0x80000000 ->
  range_contains base ram_size pa W8 = true ->
  pmp_check (csr_pmp cs) PrivS pa W8 AccLoad = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  sv39_paired_pte_read
    (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    cs base ram_size va s ram level table (pte_read_payload ram pa).
Proof.
  intros pa Hsize Hbase Hrange Hpmp Hr_pmp Hlegal Hregions Hhtif.
  subst base.
  assert (Hgeom : 0x80000000 <= bv_unsigned pa /\
      bv_unsigned pa + 8 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. apply bool_decide_eq_true_1 in Hrange.
    change (0x80000000 <= bv_unsigned pa /\
      bv_unsigned pa + 8 <= 0x80000000 + ram_size) in Hrange.
    exact Hrange. }
  destruct Hgeom as [Hlo Hhi].
  destruct (sv39_pte_address_properties va level table)
    as [Hvalid [Haligned Hnowrap]].
  assert (Hsource_lookup :
    lookup_pma (cfg_regions sail_rva20s64_platform) pa 8 = Some pma_ram_attrs).
  { apply ScalarAccessBoardDataPma.scalar_json_ram_data_pma_lookup;
      [exact Hlo | lia |].
    pose proof (bv_unsigned_in_range 64 pa). lia. }
  assert (Hsource_ptw :
    pma_check_access sail_rva20s64_platform pa W8 AccLoad false true <> None).
  { unfold pma_check_access.
    change (pma_check_range sail_rva20s64_platform pa 8 AccLoad false true <> None).
    unfold pma_check_range. change (paddr_valid pa = true) in Hvalid.
    rewrite Hvalid, Hsource_lookup. cbn. discriminate. }
  assert (Hboard_ptw : pma_check_access
      (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
      pa W8 AccLoad false true <> None).
  { destruct (scalar_sail_board_ram_pma_allows ram_size hid pa 8
      Hsize ltac:(lia) Hlo Hhi Hvalid) as [_ [_ Hptw]].
    unfold pma_check_access.
    change (pma_check_range
      (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
      pa 8 AccLoad false true <> None).
    rewrite Hptw. discriminate. }
  assert (Hregions_pte : R_pte_pma_regions sail_rva20s64_platform s).
  { unfold R_pte_pma_regions. rewrite Hregions.
    destruct scalar_configured_pma_regions_agree as [_ [_ Hpma]]. exact Hpma. }
  assert (Hpmp_profile : sv39_pte_pmp_profile (csr_pmp cs) s pa).
  { apply sv39_pte_pmp_profile_from_csr; [exact Hr_pmp|].
    intros i _. exact (Hlegal i). }
  assert (Hram_placement : sv39_pte_ram_placement 0x80000000 ram_size s pa).
  { constructor; try assumption.
    - change (bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
        bv_unsigned pa + 8).
      change (34340864 < bv_unsigned pa + 8). lia.
    - change (bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
        bv_unsigned pa + 8).
      change (201326624 < bv_unsigned pa + 8). lia. }
  pose proof (sv39_paired_pte_read_protected sail_rva20s64_platform cs
    0x80000000 ram_size va s ram level table
    Hregions_pte Hpmp_profile Hram_placement Hpmp Hsource_ptw) as Hprotected.
  destruct Hprotected as [Hpmp' _ [tr [Hrun Htxns]]].
  constructor.
  - exact Hpmp'.
  - exact Hboard_ptw.
  - exists tr. split; assumption.
Qed.

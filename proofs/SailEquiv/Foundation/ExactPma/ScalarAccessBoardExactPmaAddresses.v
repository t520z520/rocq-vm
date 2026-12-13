(** * Exact PMA agreement for all 64-bit scalar physical addresses *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import SailInterruptGenerator.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailBareTranslate ScalarAccessBoardExactPma ScalarAccessBoardHighFetchProtection.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_exact_board_pma_ends_below_4g ram_size :
  0 < ram_size <= 0x80000000 ->
  Forall (fun region =>
    bv_unsigned (ST.PMA_Region_base region) + bv_unsigned (ST.PMA_Region_size region) <= 0x100000000)
    (scalar_exact_board_pma_regions ram_size).
Proof.
  intro Hsize.
  unfold scalar_exact_board_pma_regions. apply Forall_map.
  change (Forall (fun region =>
    bv_unsigned (pma_base region) + bv_unsigned (Z_to_bv 64 (pma_size region)) <= 0x100000000)
    [mkPMARegion (Z_to_bv 64 sail_sig_base) sail_sig_size pma_mmio_attrs;
     mkPMARegion (Z_to_bv 64 0x1000) 0x1000 pma_rom_attrs;
     mkPMARegion (Z_to_bv 64 0x02000000) 0xC0000 pma_mmio_attrs;
     mkPMARegion (Z_to_bv 64 0) 0 pma_mmio_attrs;
     mkPMARegion (Z_to_bv 64 0) 0 pma_mmio_attrs;
     mkPMARegion (Z_to_bv 64 0) 0 pma_mmio_attrs;
     mkPMARegion (Z_to_bv 64 0x80000000) ram_size pma_ram_attrs]).
  do 6 (apply Forall_cons; [vm_compute; discriminate |]).
  apply Forall_cons; [|constructor].
  change (0x80000000 + bv_unsigned (Z_to_bv 64 ram_size) <= 0x100000000).
  rewrite Z_to_bv_unsigned, bv_wrap_small by
    (change (0 <= ram_size < 18446744073709551616); lia). lia.
Qed.

Lemma scalar_exact_board_pma_has_no_region_for_invalid_address ram_size pa width :
  0 < ram_size <= 0x80000000 ->
  paddr_valid pa = false ->
  Sail.matching_pma_region (scalar_exact_board_pma_regions ram_size)
    (ST.Physaddr pa) width = None.
Proof.
  intros Hsize Hinvalid.
  unfold paddr_valid in Hinvalid. apply bool_decide_eq_false_1 in Hinvalid.
  change (~ bv_unsigned pa < 72057594037927936) in Hinvalid.
  unfold Sail.matching_pma_region. cbn [Sail.bits_of_physaddr].
  rewrite SailBareTranslate.zero_extend_64_id.
  pose proof (scalar_exact_board_pma_ends_below_4g ram_size Hsize) as Hregions.
  induction Hregions as [|region rest Hregion Hrest IH].
  - reflexivity.
  - assert (Hhigh : bv_unsigned (ST.PMA_Region_base region) +
        bv_unsigned (ST.PMA_Region_size region) < bv_unsigned pa).
    { cbn beta in Hregion. lia. }
    cbn [Sail.matching_pma_region_bits_range].
    rewrite (ScalarAccessBoardHighFetchProtection.scalar_sail_pma_range_start_too_high
      pa _ _ _ Hhigh).
    exact IH.
Qed.

Theorem scalar_exact_board_data_pma_agrees_all_addresses ram_size s (store : bool) (pa : paddr) width :
  let cfg := board_to_platform_cfg (sail_rva20s64_board_config ram_size) 0 in
  let addr := ST.Physaddr pa in
  let access := if store then ST.Store ST.Data else ST.Load ST.Data in
  let acc := if store then AccStore else AccLoad in
  let fault := if store then ST.E_SAMO_Access_Fault tt else ST.E_Load_Access_Fault tt in
  let split := if Sail.is_aligned_paddr addr width then ST.CannotSplit else ST.CanSplit in
  0 < ram_size <= 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  0 < width <= 8 ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.pmaCheck addr width access ST.PBMT_PMA false) s
    (match pma_check_range cfg pa width acc false false with
     | Some _ => Values.Ok (ST.Build_Phys_Mem_Access_Info split 0)
     | None => Values.Err fault
     end) s trace.
Proof.
  intros cfg addr access acc fault split Hsize Htable Hwidth.
  destruct (paddr_valid pa) eqn:Hvalid.
  - apply scalar_exact_board_data_pma_agrees; try assumption.
    unfold paddr_valid in Hvalid. apply bool_decide_eq_true_1 in Hvalid.
    change (bv_unsigned pa < 72057594037927936) in Hvalid. lia.
  - unfold pma_check_range. rewrite Hvalid.
    pose proof (scalar_exact_board_pma_has_no_region_for_invalid_address ram_size pa width
      Hsize Hvalid) as Hselected.
    unfold Sail.pmaCheck.
    eexists. eapply run_lift_then_catch;
      [intros; reflexivity | econstructor; [reflexivity | constructor] |].
    rewrite Htable. fold addr in Hselected. rewrite Hselected.
    destruct store; constructor.
Qed.

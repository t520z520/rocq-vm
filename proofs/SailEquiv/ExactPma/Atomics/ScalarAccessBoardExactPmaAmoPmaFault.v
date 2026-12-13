(** * Exact-PMA physical PMA denial for AMO.W and AMO.D *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import Ast CSR Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed HartStateEquiv PmpEquiv
  ScalarAccessBoardAtomicRamPolicy ScalarAccessBoardAmoRamPolicy ScalarAccessPmaRangeComposition
  ScalarAccessPmpScan Sv39EquivPmpScan ScalarAccessSailPmaFault AmoEquivRam MemComposition
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAtomicRam
  ScalarAccessBoardExactPmaAddresses.

Import ListNotations.
Open Scope Z_scope.

Local Lemma sail_amo_pma_denied_when_no_region s pa width sop aq rl :
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) width = None ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr pa) width (sail_amo_access sop aq rl) ST.PBMT_PMA true)
    s (Values.Err (ST.E_SAMO_Access_Fault tt)) s trace.
Proof.
  intro Hselected. unfold Sail.pmaCheck.
  eexists. eapply run_lift_then_catch;
    [intros; reflexivity | econstructor; [reflexivity | constructor] |].
  rewrite Hselected. constructor.
Qed.

Local Lemma sail_amo_pma_denied_for_selected_region s pa width sop aq rl region :
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) width = Some region ->
  ST.PMA_readable (ST.PMA_Region_attributes region) &&
    (ST.PMA_writable (ST.PMA_Region_attributes region) &&
      Sail.pma_allows_atomic_op (ST.PMA_atomic_support (ST.PMA_Region_attributes region))
        sop width) = false ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr pa) width (sail_amo_access sop aq rl) ST.PBMT_PMA true)
    s (Values.Err (ST.E_SAMO_Access_Fault tt)) s trace.
Proof.
  intros Hselected Hdeny. unfold Sail.pmaCheck.
  eexists. eapply run_lift_then_catch;
    [intros; reflexivity | econstructor; [reflexivity | constructor] |].
  rewrite Hselected. destruct region as [base size attrs include].
  cbn beta iota zeta. cbn [Sail.override_PMA sail_amo_access].
  change (ST.PMA_readable attrs &&
    (ST.PMA_writable attrs && Sail.pma_allows_atomic_op (ST.PMA_atomic_support attrs)
      sop width) = false) in Hdeny.
  assert (Hassert : forall msg, ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl) by reflexivity.
  rewrite Hassert, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. rewrite Hdeny.
  destruct sop; cbn beta iota zeta; repeat rewrite mr_bind_return; constructor.
Qed.

(** The exact source permission filter reflects arbitrary physical AMO
    denials, including missing regions and device regions without AMO. *)
Theorem sail_exact_board_amo_pma_denied ram_size s pa aw sop aq rl :
  let cfg := board_to_platform_cfg (sail_rva20s64_board_config ram_size) 0 in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  0 < ram_size <= 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  pma_check_access cfg pa w AccAMO false false = None ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr pa) width (sail_amo_access sop aq rl) ST.PBMT_PMA true)
    s (Values.Err (ST.E_SAMO_Access_Fault tt)) s trace.
Proof.
  intros cfg w width Hsize Htable Hdeny.
  destruct (paddr_valid pa) eqn:Hvalid.
  - assert (Hwidth : 0 < width <= 8).
    { destruct aw; [change (0 < 4 <= 8)|change (0 < 8 <= 8)]; lia. }
    assert (Hbound : bv_unsigned pa + width < 2 ^ 64).
    { unfold paddr_valid in Hvalid. apply bool_decide_eq_true_1 in Hvalid.
      change (bv_unsigned pa < 72057594037927936) in Hvalid.
      change (bv_unsigned pa + width < 18446744073709551616). lia. }
    pose proof (proj1 (scalar_exact_board_pma_tables_agree ram_size Hsize)) as Hregions.
    pose proof (ScalarAccessBoardExactPmaAtomicRam.exact_sail_matching_pma_attributes
      (cfg_regions cfg) pa width Hregions ltac:(lia) Hbound) as Hlookup.
    change (match lookup_pma (cfg_regions cfg) pa width,
      Sail.matching_pma_region (scalar_exact_board_pma_regions ram_size) (ST.Physaddr pa) width with
      | Some attrs, Some selected =>
        ST.PMA_Region_attributes selected = scalar_exact_sail_pma attrs
      | None, None => True
      | _, _ => False
      end) in Hlookup.
    unfold pma_check_access, pma_check_range in Hdeny. rewrite Hvalid in Hdeny.
    change ((match lookup_pma (cfg_regions cfg) pa width with
      | Some attrs => if pma_readable attrs && pma_writable attrs && pma_amo_supported attrs then Some attrs else None
      | None => None
      end) = None) in Hdeny.
    destruct (lookup_pma (cfg_regions cfg) pa width) as [attrs|] eqn:Hattrs;
      destruct (Sail.matching_pma_region (scalar_exact_board_pma_regions ram_size)
        (ST.Physaddr pa) width) as [region|] eqn:Hselected;
      try contradiction.
    + change ((if pma_readable attrs && pma_writable attrs && pma_amo_supported attrs then Some attrs else None) = None)
        in Hdeny.
      apply (sail_amo_pma_denied_for_selected_region s pa width sop aq rl region).
      * now rewrite Htable.
      * rewrite Hlookup.
        change (pma_readable attrs &&
          (pma_writable attrs &&
            Sail.pma_allows_atomic_op
              (if pma_amo_supported attrs then ST.AMOCASQ else ST.AMONone) sop width) = false).
        destruct (pma_readable attrs), (pma_writable attrs), (pma_amo_supported attrs);
          try discriminate Hdeny; reflexivity.
    + apply sail_amo_pma_denied_when_no_region. now rewrite Htable.
  - apply sail_amo_pma_denied_when_no_region.
    rewrite Htable. exact (scalar_exact_board_pma_has_no_region_for_invalid_address
      ram_size pa width Hsize Hvalid).
Qed.

Theorem sail_exact_board_amo_phys_pma_denied ram_size cs s rom ram pa aw priv sop aq rl :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let kind := sail_amo_access sop aq rl in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccAMO = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  pma_check_access cfg pa w AccAMO false false = None ->
  exists trace,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) width (pmp_sail_priv priv)
      kind ST.PBMT_PMA (aq && rl) rl true)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace.
Proof.
  intros board cfg w width mem handle kind Hsize Hrel Hlegal Hallow Htable Hdeny.
  destruct (sail_exact_board_amo_pma_denied ram_size s pa aw sop aq rl Hsize Htable Hdeny)
    as [tpma Hpma].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpma) as Hpma_phys.
  assert (Hwidth : 0 <= width < 18446744073709551616).
  { destruct aw; [change (0 <= 4 < 18446744073709551616)|
      change (0 <= 8 < 18446744073709551616)]; lia. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa width priv
    AccAMO Hrel Hlegal Hwidth) as [tpmp Hscan].
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) width (pmp_sail_access AccAMO) (pmp_sail_priv priv))
    (s, mem) (scalar_pmp_result AccAMO (pmp_check (csr_pmp cs) priv pa w AccAMO))
    (s, mem) tpmp) in Hscan.
  rewrite Hallow in Hscan.
  assert (Hpmp : sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width kind (pmp_sail_priv priv))
    (s, mem) None (s, mem) tpmp).
  { unfold kind. rewrite sail_amo_pmp_check_agrees. exact Hscan. }
  pose proof (sail_pma_fault_checks_pmp handle (ST.Physaddr pa) width kind ST.PBMT_PMA
    (pmp_sail_priv priv) true (s, mem) (s, mem) (s, mem) (ST.E_SAMO_Access_Fault tt)
    None tpma tpmp Hpma_phys Hpmp) as Hcheck.
  exists ((tpma ++ tpmp) ++ []). unfold Sail.mem_write_ea.
  eapply run_lift_then_catch; [intros T e [regs memory]; reflexivity|exact Hcheck|constructor].
Qed.

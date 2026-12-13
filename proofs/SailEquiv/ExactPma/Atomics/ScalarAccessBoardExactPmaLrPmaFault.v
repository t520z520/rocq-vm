(** * Exact-PMA physical PMA denial for LR.W and LR.D *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed HartStateEquiv PmpEquiv
  ScalarAccessBoardAtomicRamPolicy ScalarAccessPmaRangeComposition
  ScalarAccessPmpScan Sv39EquivPmpScan ScalarAccessSailPmaFault ScalarAccessBoardLrPma
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAtomicRam
  ScalarAccessBoardExactPmaAddresses ScalarAccessBoardExactPmaAtomicPolicy.

Import ListNotations.
Open Scope Z_scope.

Local Lemma sail_lr_pma_denied_when_no_region s pa width aq rl :
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) width = None ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr pa) width (ST.LoadReserved (aq, rl, ST.Data)) ST.PBMT_PMA true)
    s (Values.Err (ST.E_Load_Access_Fault tt)) s trace.
Proof.
  intro Hselected. unfold Sail.pmaCheck.
  eexists. eapply run_lift_then_catch;
    [intros; reflexivity | econstructor; [reflexivity | constructor] |].
  rewrite Hselected. constructor.
Qed.

Local Lemma sail_lr_pma_denied_for_selected_region s pa width aq rl region :
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) width = Some region ->
  ST.PMA_readable (ST.PMA_Region_attributes region) &&
    Instances.generic_neq (EqDecision0 := ST.Decidable_eq_Reservability)
      (ST.PMA_reservability (ST.PMA_Region_attributes region)) ST.RsrvNone = false ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr pa) width (ST.LoadReserved (aq, rl, ST.Data)) ST.PBMT_PMA true)
    s (Values.Err (ST.E_Load_Access_Fault tt)) s trace.
Proof.
  intros Hselected Hdeny. unfold Sail.pmaCheck.
  eexists. eapply run_lift_then_catch;
    [intros; reflexivity | econstructor; [reflexivity | constructor] |].
  rewrite Hselected. destruct region as [base size attrs include].
  cbn beta iota zeta. cbn [Sail.override_PMA].
  change (ST.PMA_readable attrs &&
    Instances.generic_neq (EqDecision0 := ST.Decidable_eq_Reservability)
      (ST.PMA_reservability attrs) ST.RsrvNone = false) in Hdeny.
  rewrite ScalarAccessBoardLrPma.scalar_lr_pma_assert_true, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. rewrite Hdeny.
  rewrite mr_bind_return. constructor.
Qed.

(** The same exact region is selected for each valid source address. In
    particular a readable device with no reservation support rejects LR. *)
Theorem sail_exact_board_lr_pma_denied ram_size s pa aw aq rl :
  let cfg := board_to_platform_cfg (sail_rva20s64_board_config ram_size) 0 in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  0 < ram_size <= 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  pma_check_access cfg pa w AccLoad true false = None ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr pa) width (ST.LoadReserved (aq, rl, ST.Data)) ST.PBMT_PMA true)
    s (Values.Err (ST.E_Load_Access_Fault tt)) s trace.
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
      | Some attrs => if pma_readable attrs && pma_lrsc_supported attrs then Some attrs else None
      | None => None
      end) = None) in Hdeny.
    destruct (lookup_pma (cfg_regions cfg) pa width) as [attrs|] eqn:Hattrs;
      destruct (Sail.matching_pma_region (scalar_exact_board_pma_regions ram_size)
        (ST.Physaddr pa) width) as [region|] eqn:Hselected;
      try contradiction.
    + change ((if pma_readable attrs && pma_lrsc_supported attrs then Some attrs else None) = None)
        in Hdeny.
      apply (sail_lr_pma_denied_for_selected_region s pa width aq rl region).
      * now rewrite Htable.
      * rewrite Hlookup.
        change (pma_readable attrs &&
          Instances.generic_neq (EqDecision0 := ST.Decidable_eq_Reservability)
            (if pma_lrsc_supported attrs then ST.RsrvEventual else ST.RsrvNone) ST.RsrvNone = false).
        destruct (pma_readable attrs), (pma_lrsc_supported attrs); try discriminate Hdeny; reflexivity.
    + apply sail_lr_pma_denied_when_no_region. now rewrite Htable.
  - apply sail_lr_pma_denied_when_no_region.
    rewrite Htable. exact (scalar_exact_board_pma_has_no_region_for_invalid_address
      ram_size pa width Hsize Hvalid).
Qed.

(** The reserved read stops at the PMA fault before attempting any data read. *)
Theorem sail_exact_board_lr_physical_pma_denied ram_size cs s rom ram pa aw priv aq rl :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let kind := ST.LoadReserved (aq, rl, ST.Data) in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccLoad = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  pma_check_access cfg pa w AccLoad true false = None ->
  exists trace, sail_run handle
    (Sail.mem_read kind ST.PBMT_PMA (pmp_sail_priv priv) (ST.Physaddr pa) width aq (aq && rl) true)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros board cfg w width mem handle kind Hsize Hrel Hlegal Hallow Htable Hdeny.
  destruct (sail_exact_board_lr_pma_denied ram_size s pa aw aq rl Hsize Htable Hdeny)
    as (tpma & Hpma).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpma) as Hpma_phys.
  assert (Hwidth : 0 <= width < 18446744073709551616).
  { destruct aw; [change (0 <= 4 < 18446744073709551616)|
      change (0 <= 8 < 18446744073709551616)]; lia. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa width priv
    AccLoad Hrel Hlegal Hwidth) as (tpmp & Hscan).
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) width (ST.Load ST.Data) (pmp_sail_priv priv))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) priv pa w AccLoad))
    (s, mem) tpmp) in Hscan.
  rewrite Hallow in Hscan.
  assert (Hpmp : sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width kind (pmp_sail_priv priv))
    (s, mem) None (s, mem) tpmp).
  { unfold kind. rewrite sail_lr_pmp_check_is_load. exact Hscan. }
  pose proof (sail_pma_fault_checks_pmp handle (ST.Physaddr pa) width kind ST.PBMT_PMA
    (pmp_sail_priv priv) true (s, mem) (s, mem) (s, mem) (ST.E_Load_Access_Fault tt)
    None tpma tpmp Hpma_phys Hpmp) as Hcheck.
  assert (Hread : sail_run handle
    (Sail.checked_mem_read kind ST.PBMT_PMA (pmp_sail_priv priv) (ST.Physaddr pa) width aq (aq && rl) true false)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) ((tpma ++ tpmp) ++ [])).
  {
    unfold Sail.checked_mem_read.
    eapply run_lift_then_catch; [intros T e [regs memory]; reflexivity | exact Hcheck | constructor]. }
  set (trace := (tpma ++ tpmp) ++ []).
  assert (Hmeta : sail_run handle
    (Sail.mem_read_priv_meta kind ST.PBMT_PMA (pmp_sail_priv priv) (ST.Physaddr pa)
      width aq (aq && rl) true false)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) (trace ++ [])).
  { unfold Sail.mem_read_priv_meta.
    destruct aq; cbn [andb] in *.
    all: eapply sail_run_bind with (tr1 := trace) (tr2 := []); [exact Hread |].
    all: cbn beta iota zeta; apply SailRunRet. }
  exists ((trace ++ []) ++ []).
  unfold Sail.mem_read.
  eapply sail_run_bind; [exact Hmeta |].
  cbn beta iota zeta. apply SailRunRet.
Qed.

Corollary sail_exact_board_lr_physical_pma_denied_outside_ram ram_size cs s rom ram pa aw priv aq rl :
  let board := sail_rva20s64_board_config ram_size in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccLoad = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = false ->
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.mem_read (ST.LoadReserved (aq, rl, ST.Data)) ST.PBMT_PMA
      (pmp_sail_priv priv) (ST.Physaddr pa) width aq (aq && rl) true)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros board w width mem Hsize Hrel Hlegal Hallow Htable Hrange.
  pose proof (proj1 (scalar_exact_board_atomic_pma_policy ram_size 0 pa w Hsize)) as Hpolicy.
  assert (Hdeny : pma_check_access (board_to_platform_cfg
    (sail_rva20s64_board_config ram_size) 0) pa w AccLoad true false = None).
  { rewrite Hpolicy.
    change ((if range_contains (vb_ram_base board) (vb_ram_size board) pa w
      then Some pma_ram_attrs else None) = None).
    now rewrite Hrange. }
  exact (sail_exact_board_lr_physical_pma_denied ram_size cs s rom ram pa aw priv aq rl
    Hsize Hrel Hlegal Hallow Htable Hdeny).
Qed.

(** * Aligned AMO.W physical access policy on the scalar board *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  PmpEquiv HartStateEquiv SailBareTranslate SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessBootPma SailCheckedRamRead ScalarAccessBoardAmoRamPolicy
  ScalarAccessBoardLrPma ScalarAccessBoardAtomicGeometry ScalarAccessPmaRangeComposition
  ScalarAccessPmpScan Sv39EquivPmpScan MemComposition AmoEquivRam.

Open Scope Z_scope.
#[local] Existing Instance ST.Decidable_eq_amoop.

Local Lemma scalar_amo_word_pma_assert_true msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

Theorem sail_amo_pma_check_selected_aligned s (pa : paddr) bytes sop aq rl region :
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) bytes = Some region ->
  Sail.is_aligned_paddr (ST.Physaddr pa) bytes = true ->
  ST.PMA_readable (ST.PMA_Region_attributes region) = true ->
  ST.PMA_writable (ST.PMA_Region_attributes region) = true ->
  Sail.pma_allows_atomic_op (ST.PMA_atomic_support (ST.PMA_Region_attributes region))
    sop bytes = true ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr pa) bytes
      (sail_amo_access sop aq rl) ST.PBMT_PMA true)
    s (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) s trace.
Proof.
  intros Hselected Haligned Hreadable Hwritable Hatomic.
  assert (Hmag : Sail.mag_pma_check (ST.PMA_Region_attributes region)
      (sail_amo_access sop aq rl) (ST.Physaddr pa) bytes =
      ST.returnM (Values.Ok (ST.CannotSplit, 0))).
  { unfold Sail.mag_pma_check. cbn [Sail.is_mag_applicable_access sail_amo_access].
    rewrite Haligned. reflexivity. }
  unfold Sail.pmaCheck. eexists. eapply run_lift_then_catch.
  - intros. reflexivity.
  - econstructor; [reflexivity | constructor].
  - rewrite Hselected. destruct region as [base size attributes include].
    cbn beta iota zeta. cbn [Sail.override_PMA sail_amo_access].
    change (ST.PMA_writable attributes = true) in Hwritable.
    change (ST.PMA_readable attributes = true) in Hreadable.
    change (Sail.pma_allows_atomic_op (ST.PMA_atomic_support attributes) sop bytes = true)
      in Hatomic.
    change (Sail.mag_pma_check attributes
      (sail_amo_access sop aq rl) (ST.Physaddr pa) bytes =
      ST.returnM (Values.Ok (ST.CannotSplit, 0))) in Hmag.
    rewrite scalar_amo_word_pma_assert_true, mr_lift_return.
    rewrite mr_bind_return. cbn beta iota zeta.
    rewrite Hreadable, Hwritable, Hatomic. cbn [andb].
    rewrite mr_bind_return. cbn beta iota zeta.
    rewrite Hmag, mr_lift_return, mr_bind_return.
    destruct sop; cbn beta iota zeta; rewrite mr_bind_return; constructor.
Qed.

(** An atomic width accepted at eight bytes is accepted at four as well. *)
Local Lemma sail_amo_pma_allows_word atomic sop :
  Sail.pma_allows_atomic_op atomic sop 8 = true ->
  Sail.pma_allows_atomic_op atomic sop 4 = true.
Proof.
  destruct atomic; intro H; try exact H.
  change ((Instances.generic_neq sop ST.AMOCAS || true)%bool = true).
  apply Bool.orb_true_r.
Qed.

(** The same generated protection results feed announcement, read and
    commit. The matched PMP scan uses the source AccAMO decision with
    both permissions required. *)
Theorem sail_board_amo_w_checks_from_profile ram_size cs s rom ram pa priv sop aq rl :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  let access := sail_amo_access sop aq rl in
  let handle := sail_scalar_physical_effects board in
  let eff := pmp_sail_priv priv in
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W4 = true ->
  is_aligned pa W4 = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa W4 AccAMO = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists tpma tpmp twritable treadable,
    Sail.is_aligned_paddr (ST.Physaddr pa) 4 = true /\
    Sail.split_misaligned (ST.Physaddr pa) 4 0 ST.CannotSplit = ST.returnM (1, 4) /\
    sail_run handle
      (Sail.check_pma_with_pmp_priority access ST.PBMT_PMA eff (ST.Physaddr pa) 4 true)
      (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) tpma /\
    sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 4 access eff)
      (s, mem) None (s, mem) tpmp /\
    sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 4)
      (s, mem) false (s, mem) twritable /\
    sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) 4)
      (s, mem) false (s, mem) treadable.
Proof.
  intros board mem access handle eff Hsize Hrange Halign Hrelated Hlegal Hallow Htable Hhtif.
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  destruct (sail_aligned_atomic_virtual_geometry pa AW4 Halign) as [Halign_virt _].
  assert (Halign_phys : Sail.is_aligned_paddr (ST.Physaddr pa) 4 = true) by exact Halign_virt.
  destruct (sail_board_amo_d_matching_ram_region s pa 4 ltac:(lia) Hlo ltac:(lia) Htable)
    as (region & Hregion & Hread & Hwrite & Hatomic).
  destruct (sail_amo_pma_check_selected_aligned s pa 4 sop aq rl region Hregion Halign_phys
    Hread Hwrite (sail_amo_pma_allows_word _ _ (Hatomic sop))) as [tpma Hpma].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpma) as Hpma'.
  destruct (sail_lr_pma_priority_success handle _ _ eff _ _ _ _ _ Hpma')
    as [tcheck Hcheck].
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa 4 priv AccAMO
    Hrelated Hlegal ltac:(change (0 <= 4 < 18446744073709551616); lia))
    as [tpmp Hpmp].
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) 4 (pmp_sail_access AccAMO) eff)
    (s, mem) (scalar_pmp_result AccAMO (pmp_check (csr_pmp cs) priv pa W4 AccAMO))
    (s, mem) tpmp) in Hpmp.
  rewrite Hallow in Hpmp.
  assert (Hpmp' : sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 4 access eff)
    (s, mem) None (s, mem) tpmp).
  { unfold access. now rewrite sail_amo_pmp_check_agrees. }
  destruct (sail_within_mmio_readable_non_mmio_width (vb_ram_base board) (vb_ram_size board)
    s ram pa 4 ltac:(lia) Hhtif
    ltac:(change (34340864 < bv_unsigned pa + 4); lia)
    ltac:(change (201326624 < bv_unsigned pa + 4); lia)) as [treadable Hreadable].
  destruct (sail_within_mmio_writable_non_mmio_width (vb_ram_base board) (vb_ram_size board)
    s ram pa 4 ltac:(lia) Hhtif
    ltac:(change (34340864 < bv_unsigned pa + 4); lia)
    ltac:(change (201326624 < bv_unsigned pa + 4); lia)) as [twritable Hwritable].
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 4 0 ST.CannotSplit =
      ST.returnM (1, 4)).
  { apply sail_split_misaligned_aligned4.
    unfold is_aligned in Halign. apply bool_decide_eq_true_1 in Halign.
    rewrite Z.rem_mod_nonneg; [exact Halign | |lia].
    apply bv_unsigned_in_range. }
  exists tcheck, tpmp, twritable, treadable. repeat split; try assumption.
  - eapply ram_read_run_embeds_into_scalar_board with (sr := (s, ram)) (sr' := (s, ram)).
    exact Hwritable.
  - eapply ram_read_run_embeds_into_scalar_board with (sr := (s, ram)) (sr' := (s, ram)).
    exact Hreadable.
Qed.

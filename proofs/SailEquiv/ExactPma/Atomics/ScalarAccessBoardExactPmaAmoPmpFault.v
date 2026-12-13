(** * Exact-PMA physical PMP denial at an aligned AMO write announcement *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed PmpEquiv HartStateEquiv
  ScalarAccessPmpScan Sv39EquivPmpScan AmoEquivRam
  ScalarAccessPmaRangeComposition SailCheckedRamRead ScalarAccessBoardClintCheckedRead
  ScalarAccessBoardAtomicGeometry ScalarAccessBoardAmoWordRamPolicy ScalarAccessBoardAmoRamPolicy
  ScalarAccessBoardLrPma ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAtomicRam
  ScalarAccessVirtualRead MemMisalignedMacro.

Import ListNotations.
Open Scope Z_scope.

(** PMP rejects the sole aligned chunk before MMIO or a RAM announcement. *)
Theorem sail_aligned_amo_mem_write_ea_pmp_denied_from_runs {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    aw pa priv sop aq rl pbmt (state : S) (info : ST.Phys_Mem_Access_Info) tpma tpmp :
  let width := width_bytes_Z (atomic_width_to_access aw) in
  let access := sail_amo_access sop aq rl in
  sail_run handle (Sail.check_pma_with_pmp_priority access pbmt priv (ST.Physaddr pa) width true)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) width
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, width) ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width access priv)
    state (Some (ST.E_SAMO_Access_Fault tt)) state tpmp ->
  exists trace, sail_run handle
    (Sail.mem_write_ea (ST.Physaddr pa) width priv access pbmt (aq && rl) rl true)
    state (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) state trace.
Proof.
  intros width access Hpma Hsplit Hpmp.
  destruct aw; unfold width in *; cbn [atomic_width_to_access width_bytes_Z width_bytes] in *.
  all: eexists; unfold Sail.mem_write_ea.
  all: eapply run_lift_then_catch; [exact no_extra | exact Hpma |].
  all: cbn beta iota zeta; rewrite mr_bind_return.
  all: rewrite Hsplit, mr_lift_return, mr_bind_return; cbn beta iota zeta.
  all: cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing].
  all: rewrite sail_amo_write_kind_exact, mr_lift_return, mr_bind_return; cbn beta iota zeta.
  all: cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  all: rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
  all: cbn [Sail.bits_of_physaddr]; rewrite Z.mul_0_l, ScalarAccessVirtualRead.add_addr_zero.
  all: eapply run_lift_then_catch3; [exact no_extra | exact Hpmp |].
  all: cbn beta iota zeta; unfold ST.Defs.bind0.
  all: cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind].
  all: constructor.
Qed.

Theorem sail_exact_board_amo_pmp_denied_announcement ram_size cs s rom ram pa priv sop aq rl aw :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  let access := sail_amo_access sop aq rl in
  let handle := sail_scalar_physical_effects board in
  let eff := pmp_sail_priv priv in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  is_aligned pa w = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccAMO = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  exists trace, sail_run handle
    (Sail.mem_write_ea (ST.Physaddr pa) width eff access ST.PBMT_PMA (aq && rl) rl true)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace.
Proof.
  intros board mem access handle eff w width Hsize Hrange Halign Hrelated Hlegal Hdeny Htable.
  assert (Hwidth : 0 < width <= 8) by (destruct aw; cbv [width w atomic_width_to_access width_bytes_Z width_bytes]; lia).
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + width <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  destruct (sail_aligned_atomic_virtual_geometry pa aw Halign) as [Halign_virt _].
  assert (Halign_phys : Sail.is_aligned_paddr (ST.Physaddr pa) width = true) by exact Halign_virt.
  destruct (sail_exact_board_matching_ram_region ram_size s pa width
    Hsize ltac:(lia) Hlo Hhi Htable) as (region & Hregion & Hattrs).
  destruct (sail_amo_pma_check_selected_aligned s pa width sop aq rl region Hregion Halign_phys
    ltac:(rewrite Hattrs; reflexivity) ltac:(rewrite Hattrs; reflexivity)
    ltac:(rewrite Hattrs; destruct sop, aw; reflexivity)) as (tpma & Hpma).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpma) as Hpma'.
  destruct (sail_lr_pma_priority_success handle _ _ eff _ _ _ _ _ Hpma')
    as [tcheck Hcheck].
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa width priv AccAMO
    Hrelated Hlegal ltac:(change (0 <= width < 18446744073709551616); lia))
    as [tpmp Hpmp].
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) width (pmp_sail_access AccAMO) eff)
    (s, mem) (scalar_pmp_result AccAMO (pmp_check (csr_pmp cs) priv pa w AccAMO))
    (s, mem) tpmp) in Hpmp.
  rewrite Hdeny in Hpmp.
  assert (Hpmp' : sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width access eff)
    (s, mem) (Some (ST.E_SAMO_Access_Fault tt)) (s, mem) tpmp).
  { unfold access. now rewrite sail_amo_pmp_check_agrees. }
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) width 0 ST.CannotSplit =
      ST.returnM (1, width)).
  { destruct aw.
    - apply sail_split_misaligned_aligned4.
      unfold is_aligned in Halign. apply bool_decide_eq_true_1 in Halign.
      rewrite Z.rem_mod_nonneg; [exact Halign | apply bv_unsigned_in_range | lia].
    - apply ScalarAccessBoardClintCheckedRead.scalar_clint_split_aligned8.
      unfold is_aligned in Halign. apply bool_decide_eq_true_1 in Halign.
      rewrite Z.rem_mod_nonneg; [exact Halign | apply bv_unsigned_in_range | lia]. }
  exact (sail_aligned_amo_mem_write_ea_pmp_denied_from_runs handle
    ltac:(intros T err [regs memory]; reflexivity) aw pa eff sop aq rl ST.PBMT_PMA (s, mem)
    (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0) tcheck tpmp Hcheck Hsplit Hpmp').
Qed.

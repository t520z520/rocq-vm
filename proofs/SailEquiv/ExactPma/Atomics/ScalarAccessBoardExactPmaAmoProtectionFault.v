(** * Exact-PMA physical protection rejection for aligned AMO *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed HartStateEquiv PmpEquiv
  ScalarAccessPmaRangeComposition ScalarAccessPmpScan Sv39EquivPmpScan ScalarAccessSailPmaFault
  AmoEquivRam ScalarAccessBoardAmoRamPolicy ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaAtomicPolicy ScalarAccessBoardExactPmaAmoPmpFault
  ScalarAccessBoardExactPmaAmoPmaFault.

Import ListNotations.
Open Scope Z_scope.

(** Inside RAM, the sole aligned fragment reaches PMP. Outside RAM, the
    generated announcement checks PMP priority after PMA detects denial. *)
Theorem sail_exact_board_amo_protection_denied_announcement ram_size cs s rom ram pa aw priv sop aq rl :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let access := sail_amo_access sop aq rl in
  0 < ram_size <= 0x80000000 ->
  is_aligned pa w = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  (pmp_check (csr_pmp cs) priv pa w AccAMO = false \/
    pma_check_access cfg pa w AccAMO false false = None) ->
  exists trace,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) width (pmp_sail_priv priv)
      access ST.PBMT_PMA (aq && rl) rl true)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace.
Proof.
  intros board cfg w width mem handle access Hsize Halign Hrel Hlegal Htable Hdeny.
  pose proof (proj2 (proj2 (scalar_exact_board_atomic_pma_policy ram_size 0 pa w Hsize))) as Hpma_policy.
  change (pma_check_access cfg pa w AccAMO false false =
    if range_contains (vb_ram_base board) (vb_ram_size board) pa w then Some pma_ram_attrs else None)
    in Hpma_policy.
  destruct (range_contains (vb_ram_base board) (vb_ram_size board) pa w) eqn:Hrange.
  - assert (Hpmp_denied : pmp_check (csr_pmp cs) priv pa w AccAMO = false).
    { destruct Hdeny as [Hpmp_denied | Hpma_denied]; [exact Hpmp_denied|].
      rewrite Hpma_policy in Hpma_denied. discriminate. }
    exact (sail_exact_board_amo_pmp_denied_announcement ram_size cs s rom ram pa priv sop aq rl aw
      Hsize Hrange Halign Hrel Hlegal Hpmp_denied Htable).
  - destruct (sail_exact_board_amo_pma_denied ram_size s pa aw sop aq rl Hsize Htable Hpma_policy)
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
    assert (Hpmp : sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width access (pmp_sail_priv priv))
      (s, mem) (scalar_pmp_result AccAMO (pmp_check (csr_pmp cs) priv pa w AccAMO))
      (s, mem) tpmp).
    { unfold access. rewrite sail_amo_pmp_check_agrees. exact Hscan. }
    pose proof (sail_pma_fault_checks_pmp handle (ST.Physaddr pa) width access ST.PBMT_PMA
      (pmp_sail_priv priv) true (s, mem) (s, mem) (s, mem) (ST.E_SAMO_Access_Fault tt)
      _ tpma tpmp Hpma_phys Hpmp) as Hcheck.
    assert (Hsame_fault :
      (match scalar_pmp_result AccAMO (pmp_check (csr_pmp cs) priv pa w AccAMO) with
       | Some fault => fault
       | None => ST.E_SAMO_Access_Fault tt
       end) = ST.E_SAMO_Access_Fault tt).
    { destruct (pmp_check (csr_pmp cs) priv pa w AccAMO); reflexivity. }
    rewrite Hsame_fault in Hcheck.
    exists ((tpma ++ tpmp) ++ []). unfold Sail.mem_write_ea.
    eapply run_lift_then_catch; [intros T e [regs memory]; reflexivity|exact Hcheck|constructor].
Qed.

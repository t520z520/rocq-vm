(** * Exact-board physical protection denial for SC.W and SC.D *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import Ast CSR Hart PMP.
From RocqVM.Bus Require Import RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed HartStateEquiv PmpEquiv
  ScalarAccessBoardAtomicRamPolicy ScalarAccessPmaRangeComposition
  ScalarAccessPmpScan Sv39EquivPmpScan ScalarAccessSailPmaFault ScalarAccessScPma
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAtomicRam
  ScalarAccessBoardExactPmaScPmaFault ScalarAccessBoardExactPmaScPmpFault
  ScalarAccessBoardExactPmaAtomicPolicy.

Import ListNotations.
Open Scope Z_scope.

Local Lemma sail_exact_board_sc_phys_pma_denied_with_priority ram_size cs s rom ram pa aw priv aq rl :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  pma_check_access cfg pa w AccStore true false = None ->
  exists tmiss tmatch,
    sail_run handle (Sail.phys_access_check kind ST.PBMT_PMA (pmp_sail_priv priv)
      (ST.Physaddr pa) width true)
      (s, mem) (Values.Err (ST.E_SAMO_Access_Fault tt)) (s, mem) tmiss /\
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) width (pmp_sail_priv priv)
      kind ST.PBMT_PMA (aq && rl) rl true)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) tmatch.
Proof.
  intros board cfg w width mem handle kind Hsize Hrel Hlegal Htable Hdeny.
  destruct (sail_exact_board_sc_pma_denied ram_size s pa aw aq rl Hsize Htable Hdeny)
    as [tpma Hpma].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpma) as Hpma_phys.
  assert (Hwidth : 0 <= width < 18446744073709551616).
  { destruct aw; [change (0 <= 4 < 18446744073709551616)|
      change (0 <= 8 < 18446744073709551616)]; lia. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa width priv
    AccStore Hrel Hlegal Hwidth) as [tpmp Hscan].
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) width (ST.Store ST.Data) (pmp_sail_priv priv))
    (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) priv pa w AccStore))
    (s, mem) tpmp) in Hscan.
  assert (Hpmp : sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width kind (pmp_sail_priv priv))
    (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) priv pa w AccStore))
    (s, mem) tpmp).
  { unfold kind. rewrite sail_sc_pmp_check_is_store. exact Hscan. }
  pose proof (sail_pma_fault_checks_pmp handle (ST.Physaddr pa) width kind ST.PBMT_PMA
    (pmp_sail_priv priv) true (s, mem) (s, mem) (s, mem) (ST.E_SAMO_Access_Fault tt)
    _ tpma tpmp Hpma_phys Hpmp) as Hcheck.
  assert (Hannounce : sail_run handle
      (Sail.mem_write_ea (ST.Physaddr pa) width (pmp_sail_priv priv)
        kind ST.PBMT_PMA (aq && rl) rl true)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt))
      (s, mem) ((tpma ++ tpmp) ++ [])).
  { unfold Sail.mem_write_ea.
    destruct (pmp_check (csr_pmp cs) priv pa w AccStore);
      (cbn [scalar_pmp_result] in Hcheck;
       eapply run_lift_then_catch; [intros T e [regs memory]; reflexivity|exact Hcheck|constructor]). }
  unfold Sail.phys_access_check.
  destruct (pmp_check (csr_pmp cs) priv pa w AccStore).
  - exists (tpmp ++ tpma), ((tpma ++ tpmp) ++ []). split; [|exact Hannounce].
    eapply sail_run_bind; [exact Hpmp|exact Hpma_phys].
  - exists (tpmp ++ []), ((tpma ++ tpmp) ++ []). split; [|exact Hannounce].
    eapply sail_run_bind; [exact Hpmp|constructor].
Qed.

(** Both reservation outcomes report the same store access
    fault if the source PMP or PMA protection rejects SC. *)
Theorem sail_exact_board_sc_phys_protection_denied ram_size cs s rom ram pa aw priv aq rl :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  0 < ram_size <= 0x80000000 ->
  is_aligned pa w = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  (pmp_check (csr_pmp cs) priv pa w AccStore = false \/
   pma_check_access cfg pa w AccStore true false = None) ->
  exists tmiss tmatch,
    sail_run handle (Sail.phys_access_check kind ST.PBMT_PMA (pmp_sail_priv priv)
      (ST.Physaddr pa) width true)
      (s, mem) (Values.Err (ST.E_SAMO_Access_Fault tt)) (s, mem) tmiss /\
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) width (pmp_sail_priv priv)
      kind ST.PBMT_PMA (aq && rl) rl true)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) tmatch.
Proof.
  intros board cfg w width mem handle kind Hsize Halign Hrel Hlegal Htable [Hpmp|Hpma].
  - destruct (range_contains (vb_ram_base board) (vb_ram_size board) pa w) eqn:Hram.
    + exact (sail_exact_board_sc_ram_pmp_denied ram_size cs s rom ram pa aw priv aq rl
        Hsize Hram Halign Hrel Hlegal Hpmp Htable).
    + assert (Hpma : pma_check_access cfg pa w AccStore true false = None).
      { pose proof (proj1 (proj2 (scalar_exact_board_atomic_pma_policy ram_size 0 pa w Hsize))) as Hpolicy.
        change (pma_check_access cfg pa w AccStore true false =
          if range_contains (vb_ram_base board) (vb_ram_size board) pa w then Some pma_ram_attrs else None)
          in Hpolicy.
        now rewrite Hram in Hpolicy. }
      exact (sail_exact_board_sc_phys_pma_denied_with_priority ram_size cs s rom ram pa aw priv aq rl
        Hsize Hrel Hlegal Htable Hpma).
  - exact (sail_exact_board_sc_phys_pma_denied_with_priority ram_size cs s rom ram pa aw priv aq rl
      Hsize Hrel Hlegal Htable Hpma).
Qed.

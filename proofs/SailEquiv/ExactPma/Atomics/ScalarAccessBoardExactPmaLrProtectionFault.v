(** * Exact-PMA physical protection denial for LR.W and LR.D *)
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
  ScalarAccessBoardExactPmaAddresses ScalarAccessBoardExactPmaAtomicPolicy
  ScalarAccessBoardExactPmaLrPmaFault ScalarAccessBoardExactPmaLrPmpFault.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_exact_board_lr_physical_pmp_and_pma_denied ram_size cs s rom ram pa aw priv aq rl :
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
  pmp_check (csr_pmp cs) priv pa w AccLoad = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  pma_check_access cfg pa w AccLoad true false = None ->
  exists trace, sail_run handle
    (Sail.mem_read kind ST.PBMT_PMA (pmp_sail_priv priv) (ST.Physaddr pa) width aq (aq && rl) true)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros board cfg w width mem handle kind Hsize Hrel Hlegal Hpmp_denied Htable Hdeny.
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
  rewrite Hpmp_denied in Hscan.
  assert (Hpmp : sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width kind (pmp_sail_priv priv))
    (s, mem) (Some (ST.E_Load_Access_Fault tt)) (s, mem) tpmp).
  { unfold kind. rewrite sail_lr_pmp_check_is_load. exact Hscan. }
  pose proof (sail_pma_fault_checks_pmp handle (ST.Physaddr pa) width kind ST.PBMT_PMA
    (pmp_sail_priv priv) true (s, mem) (s, mem) (s, mem) (ST.E_Load_Access_Fault tt)
    (Some (ST.E_Load_Access_Fault tt)) tpma tpmp Hpma_phys Hpmp) as Hcheck.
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

(** Inside RAM a denied PMP check stops the sole aligned chunk. Outside RAM
    the exact PMA rejects LR and the generated priority check reports the
    same load access fault whether PMP allows or denies. *)
Theorem sail_exact_board_lr_physical_protection_denied ram_size cs s rom ram pa aw priv aq rl :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let kind := ST.LoadReserved (aq, rl, ST.Data) in
  0 < ram_size <= 0x80000000 ->
  is_aligned pa w = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  (pmp_check (csr_pmp cs) priv pa w AccLoad = false \/
   pma_check_access cfg pa w AccLoad true false = None) ->
  exists trace, sail_run handle
    (Sail.mem_read kind ST.PBMT_PMA (pmp_sail_priv priv) (ST.Physaddr pa) width aq (aq && rl) true)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros board cfg w width mem handle kind Hsize Halign Hrel Hlegal Htable Hdeny.
  destruct (pmp_check (csr_pmp cs) priv pa w AccLoad) eqn:Hpmp.
  - assert (Hpma : pma_check_access cfg pa w AccLoad true false = None).
    { destruct Hdeny as [Himpossible|Hpma]; [discriminate|exact Hpma]. }
    exact (sail_exact_board_lr_physical_pma_denied ram_size cs s rom ram pa aw priv aq rl
      Hsize Hrel Hlegal Hpmp Htable Hpma).
  - destruct (range_contains (vb_ram_base board) (vb_ram_size board) pa w) eqn:Hram.
    + exact (sail_exact_board_lr_pmp_denied_read ram_size cs s rom ram pa priv aq rl aw
        Hsize Hram Halign Hrel Hlegal Hpmp Htable).
    + assert (Hpma : pma_check_access cfg pa w AccLoad true false = None).
      { unfold cfg, board. rewrite (proj1 (scalar_exact_board_atomic_pma_policy ram_size 0 pa w Hsize)).
        change ((if range_contains (vb_ram_base board) (vb_ram_size board) pa w
          then Some pma_ram_attrs else None) = None).
        now rewrite Hram. }
      exact (sail_exact_board_lr_physical_pmp_and_pma_denied ram_size cs s rom ram pa aw priv aq rl
        Hsize Hrel Hlegal Hpmp Htable Hpma).
Qed.

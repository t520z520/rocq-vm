(** * Store-conditional permission checking on the concrete RAM aperture *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR Hart PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessBoardAtomicGeometry ScalarAccessBoardAtomicRamPolicy ScalarAccessScPma ScalarAccessBootPma
  ScalarAccessPmaRangeComposition ScalarAccessPmpScan Sv39EquivPmpScan
  ScalarAccessBoardScWrite.

Open Scope Z_scope.

Theorem sail_board_sc_ram_checks_from_profile ram_size cs s rom ram pa aw priv aq rl :
  let board := sail_rva20s64_board_config ram_size in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  is_aligned pa w = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccStore = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  exists tpmp tpma,
    sail_run (sail_scalar_physical_effects board)
      (Sail.pmpCheck (ST.Physaddr pa) width kind (pmp_sail_priv priv))
      (s, mem) None (s, mem) tpmp /\
    sail_run (sail_scalar_physical_effects board)
      (Sail.pmaCheck (ST.Physaddr pa) width kind ST.PBMT_PMA true)
      (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) tpma.
Proof.
  intros board w width mem kind Hsize Hrange Halign Hrelated Hlegal Hallow Htable.
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + width <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  assert (Hwidth : 0 < width < 18446744073709551616) by (destruct aw; [change (0 < 4 < 18446744073709551616) | change (0 < 8 < 18446744073709551616)]; lia).
  destruct (sail_aligned_atomic_virtual_geometry pa aw Halign) as [Halign_virt _].
  assert (Halign_phys : Sail.is_aligned_paddr (ST.Physaddr pa) width = true) by exact Halign_virt.
  destruct (sail_board_atomic_matching_ram_region s pa width ltac:(lia) Hlo ltac:(lia) Htable)
    as (region & Hregion & _ & Hwrite & Hreservable).
  destruct (sail_sc_pma_check_selected s pa width aq rl region Hregion Halign_phys Hwrite Hreservable)
    as [tpma Hpma].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpma) as Hpma'.
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa width priv AccStore
    Hrelated Hlegal ltac:(change (0 <= width < 18446744073709551616); lia)) as [tpmp Hpmp].
  change (sail_run (sail_scalar_physical_effects board)
    (Sail.pmpCheck (ST.Physaddr pa) width (ST.Store ST.Data) (pmp_sail_priv priv))
    (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) priv pa w AccStore))
    (s, mem) tpmp) in Hpmp.
  rewrite Hallow in Hpmp.
  assert (Hpmp' : sail_run (sail_scalar_physical_effects board)
      (Sail.pmpCheck (ST.Physaddr pa) width kind (pmp_sail_priv priv))
      (s, mem) None (s, mem) tpmp).
  { unfold kind. now rewrite sail_sc_pmp_check_is_store. }
  exists tpmp, tpma. exact (conj Hpmp' Hpma').
Qed.

Theorem sail_board_sc_ram_phys_check_from_profile ram_size cs s rom ram pa aw priv aq rl :
  let board := sail_rva20s64_board_config ram_size in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  is_aligned pa w = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccStore = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.phys_access_check kind ST.PBMT_PMA (pmp_sail_priv priv) (ST.Physaddr pa) width true)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) trace.
Proof.
  intros board w width mem kind Hsize Hrange Halign Hrelated Hlegal Hallow Htable.
  destruct (sail_board_sc_ram_checks_from_profile ram_size cs s rom ram pa aw priv aq rl
    Hsize Hrange Halign Hrelated Hlegal Hallow Htable) as (tpmp & tpma & Hpmp & Hpma).
  exact (sail_sc_phys_access_check_success _ (ST.Physaddr pa) width aq rl
    (pmp_sail_priv priv) (s, mem) _ tpmp tpma Hpmp Hpma).
Qed.

(** * Bare scalar load PMA faults across the CLINT aperture edges *)
From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  HartStateEquiv ClockBridge PCBridge SailPhysicalBus SailScalarPhysicalBus
  Sv39EquivPmpScan ScalarAccessPaging ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessBoardExactPmaClintApertureEdges.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_bare_clint_aperture_edge_load_fault cs priv tlb s rom ram va w :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let eff := effective_priv cs priv AccLoad in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let width := width_bytes_Z w in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) va in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s) in
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_clint_aperture_edge_crossing va width ->
  exists trace,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w []
      (LoadFault ExcLoadAccessFault va tlb) /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (s, mem) trace.
Proof.
  intros board cfg mem handle eff ai width ctx outcome Hpaging Hbare Hregions
    Hpmp Hlegal Hedge.
  assert (Hwidth : 0 < width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  exact (scalar_exact_board_bare_single_fragment_load_pma_denied 0x80000000 cs priv tlb
    s rom ram va w ltac:(lia) (scalar_clint_aperture_edge_crossing_unaligned va w Hedge)
    Hpaging Hbare Hregions Hpmp Hlegal
    (scalar_clint_aperture_edge_pma_denied va width AccLoad false false Hwidth Hedge)).
Qed.

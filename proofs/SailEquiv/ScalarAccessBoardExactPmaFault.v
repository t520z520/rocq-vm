(** * Matching scalar access faults with the exact scalar-board PMA table *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed Sv39EquivPmpScan ScalarAccessPmpScan
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses ScalarAccessSailPmaFault ScalarAccessPmaRangeComposition.

Open Scope Z_scope.

Theorem sail_load_pma_denied_on_exact_board_all_addresses ram_size rom ram cs s eff pa w :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let width := width_bytes_Z w in
  0 < ram_size <= 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  pma_check_access cfg pa w AccLoad false false = None ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists trace,
    sail_run handle
      (Sail.checked_mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
        (ST.Physaddr pa) width false false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros board cfg mem handle width Hsize Htable Hpma_denied Hrel Hlegal.
  assert (Hwidth : 0 < width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hbound : 0 <= width < bv_modulus 64).
  { change (0 <= width < 18446744073709551616). lia. }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses ram_size s false pa width
    Hsize Htable Hwidth) as [tpma Hpma].
  change (pma_check_range cfg pa width AccLoad false false = None) in Hpma_denied.
  change (sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr pa) width (ST.Load ST.Data) ST.PBMT_PMA false) s
    (match pma_check_range cfg pa width AccLoad false false with
     | Some _ => Values.Ok (ST.Build_Phys_Mem_Access_Info
         (if Sail.is_aligned_paddr (ST.Physaddr pa) width then ST.CannotSplit else ST.CanSplit) 0)
     | None => Values.Err (ST.E_Load_Access_Fault tt)
     end) s tpma) in Hpma.
  rewrite Hpma_denied in Hpma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpma) as Hpma_run.
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa width eff
    AccLoad Hrel Hlegal Hbound) as [tpmp Hscan].
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) width (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) eff pa w AccLoad))
    (s, mem) tpmp) in Hscan.
  pose proof (sail_pma_fault_checks_pmp handle (ST.Physaddr pa) width (ST.Load ST.Data)
    ST.PBMT_PMA (pmp_sail_priv eff) false (s, mem) (s, mem) (s, mem)
    (ST.E_Load_Access_Fault tt) _ tpma tpmp Hpma_run Hscan) as Hcheck.
  assert (Hresult :
    (match scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) eff pa w AccLoad) with
      | Some fault => fault
      | None => ST.E_Load_Access_Fault tt
    end) = ST.E_Load_Access_Fault tt).
  { destruct (pmp_check (csr_pmp cs) eff pa w AccLoad); reflexivity. }
  rewrite Hresult in Hcheck.
  exists (tpma ++ tpmp)%list.
  exact (sail_checked_scalar_load_pma_fault board _ _ _ _ _ _ _ _ _ Hcheck).
Qed.

Theorem sail_store_pma_denied_on_exact_board_all_addresses ram_size rom ram cs s eff pa w :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let width := width_bytes_Z w in
  0 < ram_size <= 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  pma_check_access cfg pa w AccStore false false = None ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists trace,
    sail_run handle
      (Sail.mem_write_ea (ST.Physaddr pa) width (pmp_sail_priv eff)
        (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace.
Proof.
  intros board cfg mem handle width Hsize Htable Hpma_denied Hrel Hlegal.
  assert (Hwidth : 0 < width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hbound : 0 <= width < bv_modulus 64).
  { change (0 <= width < 18446744073709551616). lia. }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses ram_size s true pa width
    Hsize Htable Hwidth) as [tpma Hpma].
  change (pma_check_range cfg pa width AccStore false false = None) in Hpma_denied.
  change (sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr pa) width (ST.Store ST.Data) ST.PBMT_PMA false) s
    (match pma_check_range cfg pa width AccStore false false with
     | Some _ => Values.Ok (ST.Build_Phys_Mem_Access_Info
         (if Sail.is_aligned_paddr (ST.Physaddr pa) width then ST.CannotSplit else ST.CanSplit) 0)
     | None => Values.Err (ST.E_SAMO_Access_Fault tt)
     end) s tpma) in Hpma.
  rewrite Hpma_denied in Hpma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpma) as Hpma_run.
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa width eff
    AccStore Hrel Hlegal Hbound) as [tpmp Hscan].
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) width (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff pa w AccStore))
    (s, mem) tpmp) in Hscan.
  pose proof (sail_pma_fault_checks_pmp handle (ST.Physaddr pa) width (ST.Store ST.Data)
    ST.PBMT_PMA (pmp_sail_priv eff) false (s, mem) (s, mem) (s, mem)
    (ST.E_SAMO_Access_Fault tt) _ tpma tpmp Hpma_run Hscan) as Hcheck.
  assert (Hresult :
    (match scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff pa w AccStore) with
      | Some fault => fault
      | None => ST.E_SAMO_Access_Fault tt
    end) = ST.E_SAMO_Access_Fault tt).
  { destruct (pmp_check (csr_pmp cs) eff pa w AccStore); reflexivity. }
  rewrite Hresult in Hcheck.
  exists (tpma ++ tpmp)%list.
  exact (sail_scalar_store_pma_fault board _ _ _ _ _ _ _ _ _ Hcheck).
Qed.

Corollary sail_load_pma_denied_on_exact_board ram_size rom ram cs s eff pa w :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let width := width_bytes_Z w in
  0 < ram_size <= 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  bv_unsigned pa + width < 2 ^ 64 ->
  paddr_valid pa = true ->
  pma_check_access cfg pa w AccLoad false false = None ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists trace,
    sail_run handle
      (Sail.checked_mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
        (ST.Physaddr pa) width false false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros board cfg mem handle width Hsize Htable _ _ Hdenied Hrelated Hlegal.
  exact (sail_load_pma_denied_on_exact_board_all_addresses ram_size rom ram cs s eff pa w
    Hsize Htable Hdenied Hrelated Hlegal).
Qed.

Corollary sail_store_pma_denied_on_exact_board ram_size rom ram cs s eff pa w :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let width := width_bytes_Z w in
  0 < ram_size <= 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  bv_unsigned pa + width < 2 ^ 64 ->
  paddr_valid pa = true ->
  pma_check_access cfg pa w AccStore false false = None ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists trace,
    sail_run handle
      (Sail.mem_write_ea (ST.Physaddr pa) width (pmp_sail_priv eff)
        (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace.
Proof.
  intros board cfg mem handle width Hsize Htable _ _ Hdenied Hrelated Hlegal.
  exact (sail_store_pma_denied_on_exact_board_all_addresses ram_size rom ram cs s eff pa w
    Hsize Htable Hdenied Hrelated Hlegal).
Qed.

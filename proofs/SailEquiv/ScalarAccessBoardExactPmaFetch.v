(** * Exact-board PMA equivalence for instruction fetches at every address *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus SailScalarPhysicalBusEmbed ScalarFetchPma ScalarAccessFetchProtectionFault
  HartStateEquiv PmpEquiv ClockBridge Sv39EquivPmpScan ScalarAccessPmpScan ScalarAccessSailPmaFault
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses.

Open Scope Z_scope.

Theorem scalar_exact_board_fetch_pma_denial_iff ram_size s (pa : paddr) w :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  0 < ram_size <= 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions ram_size ->
  pma_check_access cfg pa w AccFetch false false = None <->
  sail_fetch_pma_denied s pa (width_bytes_Z w).
Proof.
  intros board cfg Hsize Htable.
  destruct (paddr_valid pa) eqn:Hvalid.
  - pose proof Hvalid as Hvalid_bound.
    unfold paddr_valid in Hvalid_bound. apply bool_decide_eq_true_1 in Hvalid_bound.
    change (bv_unsigned pa < 72057594037927936) in Hvalid_bound.
    pose proof (proj1 (proj2 (scalar_exact_board_pma_tables_agree ram_size Hsize))) as Htables.
    cbn beta zeta in Htables.
    assert (Hwidth : 0 <= width_bytes_Z w).
    { destruct w; cbv [width_bytes_Z width_bytes]; lia. }
    assert (Hnowrap : bv_unsigned pa + width_bytes_Z w < 2 ^ 64).
    { destruct w; cbv [width_bytes_Z width_bytes]; lia. }
    pose proof (sail_scalar_fetch_pma_lookup_agrees
      (cfg_regions cfg) (scalar_exact_board_pma_regions ram_size) pa
      (width_bytes_Z w) Htables Hwidth Hnowrap) as Hagree.
    unfold pma_check_access, pma_check_range. rewrite Hvalid.
    unfold sail_fetch_pma_denied. rewrite Htable.
    destruct (lookup_pma (cfg_regions cfg) pa (width_bytes_Z w)) as [attrs|] eqn:Hsource;
      destruct (Sail.matching_pma_region (scalar_exact_board_pma_regions ram_size)
        (ST.Physaddr pa) (width_bytes_Z w)) as [selected|] eqn:Hselected;
      rewrite ?Hsource, ?Hselected in Hagree; try contradiction.
    + cbn [negb]. rewrite Hagree.
      destruct (pma_executable attrs); split; congruence.
    + split; auto.
  - split.
    + intros _. unfold sail_fetch_pma_denied. rewrite Htable.
      pose proof (scalar_exact_board_pma_has_no_region_for_invalid_address
        ram_size pa (width_bytes_Z w) Hsize Hvalid) as Hnone.
      rewrite Hnone. exact I.
    + intros _. unfold pma_check_access, pma_check_range. now rewrite Hvalid.
Qed.

Corollary scalar_exact_board_fetch_pma_denied_run ram_size rom ram s (pa : paddr) w :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions ram_size ->
  pma_check_access (board_to_platform_cfg board 0) pa w AccFetch false false = None ->
  exists trace,
    sail_run (sail_scalar_physical_effects board)
      (Sail.pmaCheck (ST.Physaddr pa) (width_bytes_Z w)
        (ST.InstructionFetch tt) ST.PBMT_PMA false)
      (s, mem) (Values.Err (ST.E_Fetch_Access_Fault tt)) (s, mem) trace.
Proof.
  intros board mem Hsize Htable Hsource.
  apply sail_instruction_pma_check_denied.
  apply (proj1 (scalar_exact_board_fetch_pma_denial_iff ram_size s pa w Hsize Htable)).
  exact Hsource.
Qed.

Theorem sail_exact_board_fetch_pma_denied_read ram_size rom ram cs s priv pa w :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let width := width_bytes_Z w in
  0 < ram_size <= 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  pma_check_access cfg pa w AccFetch false false = None ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists trace, sail_run handle
    (Sail.mem_read (ST.InstructionFetch tt) ST.PBMT_PMA (pmp_sail_priv priv)
      (ST.Physaddr pa) width false false false)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Fetch_Access_Fault tt)) (s, mem) trace.
Proof.
  intros board cfg mem handle width Hsize Htable Hdenied Hrelated Hlegal.
  assert (Hbound : 0 <= width < bv_modulus 64).
  { change (0 <= width < 18446744073709551616).
    destruct w; cbv [width width_bytes_Z width_bytes]; lia. }
  destruct (scalar_exact_board_fetch_pma_denied_run ram_size rom ram s pa w
    Hsize Htable Hdenied) as [tpma Hpma].
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa width priv
    AccFetch Hrelated Hlegal Hbound) as [tpmp Hscan].
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) width (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (s, mem) (scalar_pmp_result AccFetch (pmp_check (csr_pmp cs) priv pa w AccFetch))
    (s, mem) tpmp) in Hscan.
  pose proof (sail_pma_fault_checks_pmp handle (ST.Physaddr pa) width (ST.InstructionFetch tt)
    ST.PBMT_PMA (pmp_sail_priv priv) false (s, mem) (s, mem) (s, mem)
    (ST.E_Fetch_Access_Fault tt) _ tpma tpmp Hpma Hscan) as Hcheck.
  assert (Hresult :
    (match scalar_pmp_result AccFetch (pmp_check (csr_pmp cs) priv pa w AccFetch) with
      | Some fault => fault
      | None => ST.E_Fetch_Access_Fault tt
    end) = ST.E_Fetch_Access_Fault tt).
  { destruct (pmp_check (csr_pmp cs) priv pa w AccFetch); reflexivity. }
  rewrite Hresult in Hcheck.
  exact (sail_mem_read_ifetch_early_denial board s mem (ST.Physaddr pa) width
    ST.PBMT_PMA (pmp_sail_priv priv) _ _ Hcheck).
Qed.

Theorem sail_exact_board_fetch_bytes_pma_fault ram_size rom ram cs s translated priv
    (start pc : vaddr) (pa : paddr) w ttranslate :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let width := width_bytes_Z w in
  0 < ram_size <= 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  pma_check_access cfg pa w AccFetch false false = None ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup sail_priv_reg s = pmp_sail_priv priv ->
  ST.register_lookup sail_priv_reg translated = pmp_sail_priv priv ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt)
    (pmp_sail_priv priv)) (s, mem)
    (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttranslate ->
  exists trace, sail_run handle (Sail.fetch_bytes start pc width) (s, mem)
    (ST.FetchBytes_Exception (width := width)
      (Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc)) (translated, mem) trace.
Proof.
  intros board cfg mem handle width Hsize Htable Hdenied Hrelated Hlegal Hpriv Hpriv' Htranslate.
  destruct (sail_exact_board_fetch_pma_denied_read ram_size rom ram cs translated priv pa w
    Hsize Htable Hdenied Hrelated Hlegal) as [tread Hread].
  exact (sail_fetch_bytes_early_access_fault board mem s translated priv start pc pa
    width ST.PBMT_PMA ttranslate tread Hpriv Hpriv' Htranslate Hread).
Qed.

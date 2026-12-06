(** * Direct translations failing on the actual source board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessDirectTranslationCache
  ScalarAccessBoardRamPma ScalarAccessBoardTranslationProfile ScalarAccessBoardSourceFaultDenial ScalarAccessBoardSourceWalk
  ScalarAccessSourceTranslationFault ScalarAccessSourceRamTrace
  ScalarPagingProfilePreservation SatpModePreservation
  Sv39Equiv Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun.

Import ListNotations Sv39EquivWalkRun Sv39Equiv.
Open Scope Z_scope.

Lemma scalar_sail_board_fault_translation_trace_success ram_size hid cs tlb priv access va txns exc ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let eff := effective_priv cs priv access in
  0 < ram_size <= 0x80000000 ->
  translate_addr_direct cfg cs tlb priv access va txns (TransFault exc) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  Forall scalar_ram_load_store_success txns.
Proof.
  intros board cfg base size eff Hsize Hsource Hbus.
  inversion Hsource as [ | effective Hactive Hcanon | |
    entry effective Hactive Hcanon Hlookup Hdeny | |
      walk exc' effective Hactive Hcanon Hlookup Hptw]; subst txns exc; try solve [constructor].
    set (table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs))).
    assert (Hroot : bv_unsigned table = satp_ppn (csr_satp cs)).
    { unfold table. pose proof (sail_satp_ppn_eq (csr_satp cs)) as Hppn.
      unfold to_sail_word in Hppn. exact Hppn. }
    rewrite <- Hroot in Hptw.
    exact (scalar_sail_board_ptw_trace_success ram_size hid cs eff access va 2 table
      walk None (Some exc') base ram Hsize eq_refl Hptw Hbus).
Qed.

Theorem scalar_sail_board_source_translation_fault ram_size hid h s rom ram access va txns exc :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let cs := hart_csr h in
  let tlb := hart_tlb h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv access in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sv39_permission_access access (pmp_sail_access access) ->
  scalar_pte_pma_denial_reflects_to_sail cfg ->
  translate_addr_direct cfg cs tlb priv access va txns (TransFault exc) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  exists tr context fault,
    sail_run (sail_scalar_physical_effects board)
      (Sail.translateAddr (ST.Virtaddr va) (pmp_sail_access access) (pmp_sail_priv eff))
      (s, mem) (Values.Err (context, tt)) (s, mem) tr /\
    ptw_read_txns base size tr = txns /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code exc) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false /\
    sv39_walk_exception access fault = exc /\
    (exists exception, context = Sail.make_exception_context exception va false None).
Proof.
  intros board cfg cs tlb priv eff base size mem Hsize Hrel Hcache Hpaging Hsatp
    [Hpma Hhtif Hukte Hsse Hpbmt] Hlegal Haccess Hreflect Hsource Hbus.
  pose proof (scalar_sail_board_fault_translation_trace_success ram_size hid cs tlb priv
    access va txns exc ram Hsize Hsource Hbus) as Hsuccessful.
  apply (scalar_source_direct_translation_fault_runs_sail board cfg h s rom ram access va txns exc
    Hrel Hcache (scalar_paging_registers_from_hart h s eff Hrel Hpaging Hsatp)
    Haccess (fun _ => Hukte) Hsse Hpbmt).
  - exact (scalar_sail_board_ram_pte_reads_paired ram_size hid cs va s ram Hsize
      (R_hart_pmp _ _ Hrel) Hlegal Hpma Hhtif).
  - exact (scalar_sail_board_cfg_pte_denials_pair_source ram_size hid cs base va s ram
      Hsize eq_refl (R_hart_pmp _ _ Hrel) Hlegal Hpma Hhtif Hreflect).
  - exact Hsource.
  - exact Hsuccessful.
  - exact Hbus.
Qed.

(** With the complete JSON RAM aperture, the two PTE permission maps agree
    on denials. Differences in the device apertures are immaterial to PTEs. *)
Lemma scalar_full_sail_board_pte_pma_denial_reflects hid :
  scalar_pte_pma_denial_reflects_to_sail
    (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) hid).
Proof.
  intros pa Hdeny.
  change (pma_check_range sail_rva20s64_platform pa 8 AccLoad false true = None).
  unfold pma_check_range at 1.
  destruct (paddr_valid pa) eqn:Hvalid; [|reflexivity].
  change (pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) hid)
    pa 8 AccLoad false true = None) in Hdeny.
  unfold sail_rva20s64_platform, mkPlatformConfig. cbn [cfg_regions lookup_pma].
  destruct (pma_region_contains
    (mkPMARegion (Z_to_bv 64 0x1000) 0x1000 pma_rom_attrs) pa 8); [reflexivity|].
  destruct (pma_region_contains
    (mkPMARegion (Z_to_bv 64 0x02000000) 0x10000000 pma_mmio_attrs) pa 8);
    [reflexivity|].
  destruct (pma_region_contains
    (mkPMARegion (Z_to_bv 64 0x80000000) 0x80000000 pma_ram_attrs) pa 8)
    eqn:Hram; [|reflexivity].
  apply bool_decide_eq_true_1 in Hram.
  cbn [pma_base pma_size] in Hram.
  rewrite Z_to_bv_unsigned in Hram.
  rewrite bv_wrap_small in Hram by (change (bv_modulus 64) with (2^64); lia).
  destruct Hram as [Hlo Hhi].
  unfold pma_check_range in Hdeny. rewrite Hvalid in Hdeny.
  rewrite scalar_sail_board_ram_pma_lookup in Hdeny by (try assumption; lia).
  discriminate.
Qed.

(** A smaller source aperture cannot globally reflect PTE PMA denials to
    the fixed JSON table: the final W8 PTE address still fits in JSON RAM. *)
Lemma scalar_smaller_sail_board_pte_pma_denial_differs ram_size hid :
  0 < ram_size < 0x80000000 ->
  ~ scalar_pte_pma_denial_reflects_to_sail
      (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid).
Proof.
  intros Hsize Hreflect.
  set (pa := Z_to_bv 64 0xfffffff8).
  assert (Hsource :
    pma_check_access (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
      pa W8 AccLoad false true = None).
  { destruct (pma_check_access (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
      pa W8 AccLoad false true) eqn:Hallow; [|reflexivity].
    assert (Hnonnone :
      pma_check_access (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
        pa W8 AccLoad false true <> None) by (rewrite Hallow; discriminate).
    pose proof (scalar_sail_board_pte_allow_implies_ram_range ram_size hid pa ltac:(lia) Hnonnone)
      as Hrange.
    unfold range_contains in Hrange. apply bool_decide_eq_true_1 in Hrange.
    change (0x80000000 <= 0xfffffff8 /\ 0x100000000 <= 0x80000000 + ram_size) in Hrange.
    lia. }
  specialize (Hreflect pa Hsource).
  vm_compute in Hreflect. discriminate.
Qed.

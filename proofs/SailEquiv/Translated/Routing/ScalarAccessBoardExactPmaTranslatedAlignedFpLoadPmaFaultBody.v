(** * Arbitrary-entry body for a translated aligned FP load denied by PMA *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPma ScalarAccessPaging ScalarPagingProfilePreservation
  SatpModePreservation Sv39EquivPmpScan Sv39EquivWalkRun ScalarAccessDirectTranslationCache
  Sv39EquivWalkBody
  ScalarAccessSourceTranslation ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaFpAlignedLoadVirtualFault ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaLoadFragmentDenial ScalarAccessBoardExactPmaFpAlignedLoadPmpWitness
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaAddresses BoardMmioTrace
  ScalarAccessFpLoadExecution.

Open Scope Z_scope.
Import ListNotations.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_translated_aligned_fp_load_pma_fault_body
    `{FloatOps} h sys va pa fmt (walk : list (BusReq * BusResp)) tlb_data :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let w := scalar_fp_access_width fmt in
  let ram := sys_ram sys in
  is_aligned va w = true ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  scalar_source_single_hart sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pma_check_range cfg pa (width_bytes_Z w) AccLoad false false = None ->
  scalar_exact_board_translated_load_access_fault_body sys h va va w tlb_data
    (fun data devices => data = walk /\ devices = []).
Proof.
  intros cs priv tlb eff w ram Haligned Hactive Hsource Hram Hsingle Hpaging Hsatp Hlegal Hpma.
  intros body Hhart Hcache Hhartid Hclint Hcontrols.
  pose proof (scalar_paging_registers_from_hart h body eff Hhart
    Hpaging Hsatp) as Hregisters.
  pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_pma _ _ Hcontrols) as Hmam.
  pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_htif _ _ Hcontrols) as Hhtif.
  pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_ukte _ _ Hcontrols) as Huser.
  pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_sse _ _ Hcontrols) as Hsse.
  pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_pbmte _ _ Hcontrols) as Hpbmt.
  assert (Hsource_single : scalar_source_single_hart sys) by exact Hsingle.
  pose proof (scalar_source_direct_translation_runs_sail_with_trace board cfg h body
    (sys_rom sys) ram AccLoad va walk pa tlb_data Hhart Hcache Hregisters
    Sv39PermLoad (fun _ => Huser) Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va body ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 body
        ltac:(lia) Hmam)
      (R_hart_pmp _ _ Hhart)
      Hlegal Hhtif)
    Hsource Hram) as Hwalk_run.
  destruct Hwalk_run as (translated & ttrans & Htranslate & Hwalk_trace &
    Htranslated & Hcache' & Hframe).
  assert (Hregions : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) body =
    scalar_exact_board_pma_regions 0x80000000) by exact Hmam.
  assert (Hregions' : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hregions. }
  pose proof (scalar_paging_registers_from_hart (set_tlb h tlb_data) translated eff
    Htranslated Hpaging Hsatp) as Hpaging_translated.
  destruct (sail_scalar_is_vmem_active_board board
    (mkSailPhysicalMemory (sys_rom sys) ram) cs eff translated Hpaging_translated)
    as (tfaultpage & Hfaultpage).
  rewrite Hactive in Hfaultpage.
  assert (Hranges : scalar_virtual_ranges (translation_active cs eff) va w =
    [(va, width_bytes w)]).
  { exact (scalar_virtual_ranges_aligned va w (translation_active cs eff) Haligned). }
  assert (Hai : ST.AccessInfo_eff_privilege
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} = pmp_sail_priv eff)
    by reflexivity.
  assert (Hgva : Sail.access_is_gva
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} = false).
  { unfold Sail.access_is_gva. destruct eff; reflexivity. }
  pose proof (@scalar_exact_board_fp_aligned_load_pma_virtual_fault
    h tlb body (sys_rom sys) ram fmt va pa
    {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
       ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
    tlb_data translated walk ttrans tfaultpage
    Hregisters Haligned Hranges Hregions Hregions' Hai Hgva
    (R_hart_pmp _ _ Htranslated) Hlegal
    Hpma Hsource Hram Htranslate Hfaultpage) as (Hload & Hvirtual_exists).
  destruct Hvirtual_exists as (tread & Hvirtual).
  exists translated, walk, [], tread.
  split; [split; reflexivity|].
  split; [exact Hvirtual|].
  split; [exact Hload|].
  assert (Hwalk_success : Forall scalar_ram_load_store_success walk).
  { exact (scalar_direct_success_translation_load_store_trace
      cfg cs tlb priv AccLoad va walk pa tlb_data Hsource). }
  pose proof (scalar_successful_ram_transactions_routable board walk ram ram
    Hwalk_success Hram) as Hrequests.
  split.
  { assert (Hsys : scalar_source_board_ram sys ram = sys).
    { unfold ram. destruct sys. reflexivity. }
    exact (eq_ind (scalar_source_board_ram sys ram)
      (fun final => bus_txns_step
        (bus_route_step board (MasterHart 0)) walk sys final)
      (scalar_sail_board_ram_trace_routes 0x80000000 walk sys ram Hsingle Hrequests Hram)
      sys Hsys). }
  split.
  { apply sail_board_ram_traffic_projects_empty.
    assert (Hrange : Forall
      (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) walk).
    { unfold scalar_ram_macro_requests in Hrequests.
      eapply Forall_impl; [|exact Hrequests].
      intros [req resp] Htxn. exact (proj1 Htxn). }
    exact Hrange. }
  split; [exact Htranslated|].
  split; [exact Hcache'|exact Hframe].
Qed.

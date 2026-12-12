(** Callback bodies for aligned translated FP load faults, with only hart/cache/control framing. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  SailPostlude
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPma ScalarAccessPaging ScalarPagingProfilePreservation
  SatpModePreservation Sv39EquivPmpScan Sv39EquivWalkRun ScalarAccessDirectTranslationCache
  Sv39EquivWalkBody ScalarAccessSourceTranslation ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaFpAlignedLoadVirtualFault ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaLoadFragmentDenial ScalarAccessBoardExactPmaFpAlignedLoadPmpWitness
  ScalarAccessAlignedLoadPmpRun ScalarAccessAlignedPmpDenial ScalarAccessFaultAddress
  ScalarAccessVirtualRead ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaAddresses BoardMmioTrace
  ScalarAccessFpLoadExecution ScalarAccessBoardControls ScalarAccessBoardTranslationProfile
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessDataPmaAccess
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore ScalarAccessTrapHandler.
From RocqVMProofs.SailEquiv Require Import ClintEquiv_Profile ClockBridge PCBridge ScalarAccessOrdinaryTrapHandler.
Open Scope Z_scope.
Import ListNotations.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition sail_tlb_reg := ST.R_vector_64_option_TLB_Entry ST.tlb.

Definition scalar_exact_board_translated_load_access_fault_body_no_device_frames
    (sys : SysState) (h : HartState) (va fault_va : vaddr) (w : AccessWidth) (tlb_data : TlbState)
    (matches : list BusTxn -> list BusTxn -> Prop) : Prop :=
  let cs := hart_csr h in let priv := hart_priv h in let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  forall body, R_hart h body -> R_scalar_direct_translation_cache tlb body ->
    scalar_exact_board_sv39_controls 0x80000000 body ->
    exists translated data_trace devices tread,
      matches data_trace devices /\
      sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
        (body, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
          scalar_fault_context true false fault_va (Sail.zeros' 5), sail_pc translated)))
        (translated, mem) tread /\
      load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_trace
        (LoadFault ExcLoadAccessFault fault_va tlb_data) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_trace sys sys /\
      board_mmio_trace board data_trace = devices /\
      R_hart (set_tlb h tlb_data) translated /\
      R_scalar_direct_translation_cache tlb_data translated /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body).

Theorem scalar_exact_board_translated_aligned_fp_load_pmp_fault_body_no_device_frames
    `{FloatOps} h sys va pa fmt (walk : list (BusReq * BusResp)) tlb_data attrs :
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
  pmp_check (csr_pmp cs) eff pa w AccLoad = false ->
  pma_check_range cfg pa (width_bytes_Z w) AccLoad false false = Some attrs ->
  scalar_exact_board_translated_load_access_fault_body_no_device_frames sys h va va w tlb_data
    (fun data devices => data = walk /\ devices = []).
Proof.
  intros cs priv tlb eff w ram Haligned Hactive Hsource Hram Hsingle Hpaging Hsatp Hlegal Hdeny Hpma.
  intros entry Hhart Hcache Hcontrols.
  pose proof (scalar_paging_registers_from_hart h entry eff Hhart
    Hpaging Hsatp) as Hregisters.
  pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_pma _ _ Hcontrols) as Hmam.
  pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_htif _ _ Hcontrols) as Hhtif.
  pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_ukte _ _ Hcontrols) as Huser.
  pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_sse _ _ Hcontrols) as Hsse.
  pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_pbmte _ _ Hcontrols) as Hpbmt.
  assert (Hsource_single : scalar_source_single_hart sys) by exact Hsingle.
  pose proof (scalar_source_direct_translation_runs_sail_with_trace board cfg h entry
    (sys_rom sys) ram AccLoad va walk pa tlb_data Hhart Hcache Hregisters
    Sv39PermLoad (fun _ => Huser) Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va entry ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 entry
        ltac:(lia) Hmam)
      (R_hart_pmp _ _ Hhart)
      Hlegal Hhtif)
    Hsource Hram) as Hwalk_run.
  destruct Hwalk_run as (translated & ttrans & Htranslate & Hwalk_trace &
    Htranslated & Hcache' & Hframe).
  assert (Hregions : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) entry =
    scalar_exact_board_pma_regions 0x80000000) by exact Hmam.
  assert (Hregions' : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hregions. }
  pose proof (scalar_paging_registers_from_hart (set_tlb h tlb_data) translated eff
    Htranslated Hpaging Hsatp) as Hpaging_translated.
  destruct (sail_scalar_is_vmem_active_board board
    (mkSailPhysicalMemory (sys_rom sys) ram) cs eff entry Hregisters)
    as (tpage & Hpage).
  destruct (sail_scalar_is_vmem_active_board board
    (mkSailPhysicalMemory (sys_rom sys) ram) cs eff translated Hpaging_translated)
    as (tfaultpage & Hfaultpage).
  rewrite Hactive in Hpage, Hfaultpage.
  assert (Hai : ST.AccessInfo_eff_privilege
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} = pmp_sail_priv eff)
    by reflexivity.
  assert (Hgva : Sail.access_is_gva
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} = false).
  { unfold Sail.access_is_gva. destruct eff; reflexivity. }
  assert (Hwidth : 0 < width_bytes_Z w <= 8).
  { destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 translated
    false pa (width_bytes_Z w) ltac:(lia) Hregions' Hwidth) as (tpma & Hsail_pma).
  unfold cfg, board in Hpma. cbv beta iota zeta in Hsail_pma. rewrite Hpma in Hsail_pma.
  assert (Hallow_pma : scalar_data_pma_allows translated false pa (width_bytes_Z w)).
  { exists tpma. exact Hsail_pma. }
  pose proof (scalar_exact_board_translated_alignment_eq cs priv AccLoad tlb va walk pa
    tlb_data w Hsource) as Haligned_pa_eq.
  assert (Hpa_aligned : is_aligned pa w = true) by congruence.
  destruct (sail_aligned_load_pmp_denied_from_board board (sys_rom sys) ram cs translated
    eff pa w Hpa_aligned Hallow_pma (R_hart_pmp _ _ Htranslated) Hlegal Hdeny)
    as (tread & Hphysical).
  cbv zeta in Hphysical. fold eff in Hphysical.
  pose proof (sail_scalar_fault_address_paged handle
    {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
       ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
    va pa pa (translated, mkSailPhysicalMemory (sys_rom sys) ram)
    tfaultpage Hfaultpage) as Haddress.
  assert (Hsame : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. rewrite Z.sub_diag. apply bv_add_Z_0. }
  rewrite Hsame in Haddress.
  destruct (sail_vmem_read_aligned_load_pmp_denied board entry translated
    (sys_rom sys) ram va pa w
    {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
       ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
    true tpage ttrans tread tfaultpage Haligned Hgva Hpage Htranslate Hphysical Haddress)
    as (t_read & Hvirtual).
  assert (Hload : load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk
    (LoadFault ExcLoadAccessFault va tlb_data)).
  { exact (scalar_aligned_load_pmp_denied_source translate_addr_direct cfg cs priv []
      tlb tlb_data va pa w walk Haligned Hsource Hdeny). }
  exists translated, walk, [], t_read.
  split; [split; reflexivity|].
  split; [exact Hvirtual|].
  split; [exact Hload|].
  split; [exact (eq_ind (scalar_source_board_ram sys ram)
      (fun final => bus_txns_step (bus_route_step board (MasterHart 0)) walk sys final)
      (scalar_sail_board_ram_trace_routes 0x80000000 walk sys ram Hsingle
        (scalar_successful_ram_transactions_routable board walk ram ram
          (scalar_direct_success_translation_load_store_trace
            cfg cs tlb priv AccLoad va walk pa tlb_data Hsource) Hram) Hram)
      sys ltac:(unfold scalar_source_board_ram; destruct sys; reflexivity))|].
  split.
  { apply sail_board_ram_traffic_projects_empty.
    assert (Hwalk_success : Forall scalar_ram_load_store_success walk).
    { exact (scalar_direct_success_translation_load_store_trace
        cfg cs tlb priv AccLoad va walk pa tlb_data Hsource). }
    pose proof (scalar_successful_ram_transactions_routable board walk ram ram
      Hwalk_success Hram) as Hrequests.
    assert (Hrange : Forall
      (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) walk).
    { unfold scalar_ram_macro_requests in Hrequests.
      eapply Forall_impl; [|exact Hrequests].
      intros [req resp] Htxn. exact (proj1 Htxn). }
    exact Hrange. }
  split; [exact Htranslated|].
  split; [exact Hcache'|].
  exact Hframe.
Qed.

Theorem scalar_exact_board_translated_aligned_fp_load_pma_fault_body_no_device_frames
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
  scalar_exact_board_translated_load_access_fault_body_no_device_frames sys h va va w tlb_data
    (fun data devices => data = walk /\ devices = []).
Proof.
  intros cs priv tlb eff w ram Haligned Hactive Hsource Hram Hsingle Hpaging Hsatp Hlegal Hpma.
  intros body Hhart Hcache Hcontrols.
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

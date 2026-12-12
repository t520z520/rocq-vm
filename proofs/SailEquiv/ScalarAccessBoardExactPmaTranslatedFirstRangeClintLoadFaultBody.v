(** * Arbitrary-entry body for a translated first-range CLINT load fault *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPma ScalarAccessPaging ScalarPagingProfilePreservation
  SatpModePreservation Sv39EquivPmpScan Sv39EquivWalkRun ScalarAccessDirectTranslationCache
  Sv39EquivWalkBody
  ScalarAccessSourceTranslation ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessAlignedVirtualLoad
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaAddresses BoardMmioTrace
  ScalarAccessBoardExactPmaClintTranslatedFirstLoadRangeVirtual
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual.

Open Scope Z_scope.
Import ListNotations.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_translated_first_range_clint_load_fault_body
    `{FloatOps} h sys va pa w len second (walk : list (BusReq * BusResp)) tlb_data :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let chunk := scalar_uniform_width pa len in
  let allowed := pmp_check (csr_pmp cs) eff pa chunk AccLoad in
  let suffix := if allowed then [scalar_clint_window_load_fault_txn pa chunk] else [] in
  is_aligned va w = false ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  scalar_source_single_hart sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_clint_window pa (Z.of_nat len) ->
  scalar_aligned_odd_range pa len = false ->
  (allowed = true -> scalar_clint_native_register_rejected pa chunk) ->
  scalar_exact_board_translated_load_access_fault_body sys h va va w tlb_data
    (fun data devices =>
      data = walk ++ suffix /\
      devices = suffix).
Proof.
  intros cs priv tlb eff ram chunk allowed suffix Hmis Hplan Hactive Hsource Hram
    Hsingle Hpaging Hsatp Hlegal Hwindow Hnative Hreject.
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
  destruct (sail_scalar_is_vmem_active_board board
    (mkSailPhysicalMemory (sys_rom sys) ram) cs eff body Hregisters)
    as (tpage & Hpage).
  rewrite Hactive in Hpage.
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hgva : Sail.access_is_gva ai = false).
  { unfold ai, Sail.access_is_gva. destruct eff; reflexivity. }
  assert (Hhartid' : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0).
  { rewrite Hframe by discriminate. exact Hhartid. }
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb_data va pa AccLoad
    walk sys Hsingle Hsource Hram) as Hroute.
  destruct (scalar_exact_board_clint_first_range_virtual_load_fault va pa w len second cs priv tlb
    tlb_data walk sys sys body translated ai tpage ttrans tfaultpage Hmis Hactive Hplan
    Hsource Hroute Hwindow Hnative Hreject eq_refl Hgva Hpage Htranslate Hfaultpage Hhartid'
    Hregions' (R_hart_pmp _ _ Htranslated) Hlegal) as (tread & Hvirtual & Hload & Htail & Hbus).
  exists translated, (walk ++ suffix), suffix, tread.
  split; [split; reflexivity|].
  split; [exact Hvirtual|].
  split; [exact Hload|].
  split; [exact Hbus|].
  split.
  { unfold suffix, allowed.
    apply (scalar_exact_board_clint_translated_load_fault_projection cs priv tlb tlb_data va pa chunk
      walk ram Hsource Hram).
    unfold scalar_clint_window in *.
    destruct (scalar_paged_two_range_split va w len second Hplan) as (Hlength & _ & _).
    pose proof (scalar_uniform_width_covers pa len) as Hcover.
    cbv zeta in Hcover. fold chunk in Hcover.
    assert (0 < len)%nat by (destruct w; cbv [width_bytes_Z width_bytes] in Hlength; lia).
    assert (width_bytes chunk <= len)%nat.
    { destruct (len / width_bytes chunk)%nat; cbn in Hcover; [lia | nia]. }
    unfold width_bytes_Z. lia. }
  exact (conj Htranslated (conj Hcache' Hframe)).
Qed.

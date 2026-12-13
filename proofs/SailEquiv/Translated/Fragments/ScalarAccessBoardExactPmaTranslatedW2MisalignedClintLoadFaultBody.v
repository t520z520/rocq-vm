(** * Translated W2 singleton body for a misaligned FLW fault in CLINT *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import ClintEquiv_Profile.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPma ScalarAccessPaging ScalarPagingProfilePreservation
  SatpModePreservation Sv39EquivPmpScan Sv39EquivWalkRun ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPmaTranslationReflect
  Sv39EquivWalkBody ScalarAccessSourceTranslation ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaAddresses BoardMmioTrace
  ScalarAccessVirtualRead ScalarAccessFaultAddress ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaClintTranslatedMisalignedLoad ScalarAccessBoardExactPmaClintMisalignedLoadPhysical ScalarAccessBoardExactPmaClintW2MisalignedLoadPhysical
  ScalarAccessBoardExactPmaClintApertureMisalignedLoad
  ScalarAccessBoardExactPmaTranslatedMisalignedClintLoadVirtual
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_translated_w2_misaligned_clint_load_fault_body
    `{FloatOps} h sys va pa fault (walk : list (BusReq * BusResp)) tlb_data suffix :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  is_aligned va W2 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W2 = [(va, width_bytes W2)] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) ->
  bus_txns_step ram_bus walk ram ram ->
  scalar_clint_window pa 2 ->
  scalar_clint_aperture_misaligned_load_trace pa W2 cs priv sys fault suffix ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va W2 (walk ++ suffix)
    (LoadFault ExcLoadAccessFault (scalar_fault_address va pa fault) tlb_data) ->
  bus_txns_step bus (walk ++ suffix) sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_load_access_fault_body sys h va
    (scalar_fault_address va pa fault) W2 tlb_data
    (fun data devices => data = walk ++ suffix /\ devices = suffix).
Proof.
  intros cs priv tlb eff ram Halign Hactive Hplan Hsource Hram Hwindow Htrace Hload Hwhole
    Hpaging Hsatp Hlegal.
  pose proof (scalar_exact_board_clint_misaligned_load_suffix_projects
    pa W2 cs priv sys fault suffix Htrace) as Hprojection.
  pose proof (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb_data va pa
    AccLoad walk suffix ram Hsource Hram) as Hdata_projection.
  intros body Hhart Hcache Hhartid Hclint Hcontrols.
  pose proof (scalar_paging_registers_from_hart h body eff Hhart Hpaging Hsatp) as Hregisters.
  pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_pma _ _ Hcontrols) as Hmam.
  pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_htif _ _ Hcontrols) as Hhtif.
  pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_ukte _ _ Hcontrols) as Huser.
  pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_sse _ _ Hcontrols) as Hsse.
  pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_pbmte _ _ Hcontrols) as Hpbmt.
  pose proof (scalar_source_direct_translation_runs_sail_with_trace board cfg h body
    (sys_rom sys) ram AccLoad va walk pa tlb_data Hhart Hcache Hregisters
    Sv39PermLoad (fun _ => Huser) Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va body ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 body ltac:(lia) Hmam)
      (R_hart_pmp _ _ Hhart) Hlegal Hhtif) Hsource Hram)
    as Hwalk_run.
  destruct Hwalk_run as (translated & ttrans & Htranslate & Hwalk_trace &
    Htranslated & Hcache' & Hframe).
  assert (Hregions : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) body =
    scalar_exact_board_pma_regions 0x80000000) by exact Hmam.
  assert (Hregions' : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hregions. }
  pose proof (scalar_paging_registers_from_hart (set_tlb h tlb_data) translated eff
    Htranslated Hpaging Hsatp) as Htranslated_regs.
  destruct (sail_scalar_is_vmem_active_board board
    (mkSailPhysicalMemory (sys_rom sys) ram) cs eff translated Htranslated_regs)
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
  assert (Hclint' : R_clint_hart_zero (sys_clint sys) translated).
  { destruct Hclint. constructor; rewrite Hframe by discriminate; assumption. }
  destruct (scalar_exact_board_clint_w2_misaligned_load_fault_physical
    pa cs priv tlb_data sys translated fault suffix Hwindow Htrace Hhartid' Hclint'
    Hregions' (R_hart_pmp _ _ Htranslated) Hlegal) as (tphysical & Hphysical).
  pose proof (scalar_exact_board_translated_misaligned_clint_load_virtual_fault
    va pa fault (scalar_fault_address va pa fault) W2 ai body translated
    (mkSailPhysicalMemory (sys_rom sys) ram) tpage ttrans tfaultpage tphysical
    eq_refl Hgva Hplan Hpage Htranslate Hfaultpage Hphysical) as Hvirtual.
  destruct Hvirtual as (tread & Hvirtual_run).
  (* Reassemble the checked body contract. *)
  exists translated, (walk ++ suffix), suffix, tread.
  split; [split; reflexivity|].
  split; [exact Hvirtual_run|].
  split; [exact Hload|].
  split; [exact Hwhole|].
  split.
  - change (board_mmio_trace (sail_rva20s64_board_config 0x80000000)
      (walk ++ suffix) = suffix).
    change (board_mmio_trace (sail_rva20s64_board_config 0x80000000)
      (walk ++ suffix) =
      board_mmio_trace (sail_rva20s64_board_config 0x80000000) suffix)
      in Hdata_projection.
    rewrite Hdata_projection.
    change (board_mmio_trace (sail_rva20s64_board_config 0x80000000) suffix = suffix)
      in Hprojection.
    exact Hprojection.
  - split; [exact Htranslated | split; [exact Hcache' | exact Hframe]].
Qed.

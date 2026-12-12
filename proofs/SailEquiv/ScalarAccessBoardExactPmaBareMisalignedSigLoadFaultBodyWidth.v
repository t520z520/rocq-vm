(** * Bare misaligned SIG load traps with exact device transactions *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  BoardMmioTrace ScalarAccessSourceBoardMacro ScalarAccessSetupPmm ScalarMstatusModePreservation
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan ScalarAccessPointerMask ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaDataWalkRouteTotal ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultPhysical
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource
  ScalarAccessBoardExactPmaBareLoadDenial ScalarAccessBareTranslation ScalarAccessFaultAddress
  ScalarAccessVirtualRead ScalarAccessSourceGeometry ScalarAccessTrapHandler
  ScalarAccessOrdinaryTrapHandler HartStateEquiv PmpEquiv PCBridge ClockBridge MemComposition
  ScalarAccessAlignedSource ScalarAccessDirectTranslationCache RamChunks ScalarAccessMisalignedRam
  ScalarAccessBoardExactPmaTranslatedSigMisalignedLoadCases
  ScalarAccessBoardExactPmaTranslatedSigMisalignedLoadFirstFaultSource
  ScalarAccessBoardExactPmaTranslatedSigMisalignedLoadFirstFaultPhysical
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformSplitLoadSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformSplitLoadPhysical
  ScalarAccessBoardExactPmaTranslatedSigPlatformSplitLoadPmpPhysical.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_bare_misaligned_sig_load_fault_body_width h sys va w :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  is_aligned va w = false ->
  range_contains sail_sig_base sail_sig_size va w = true ->
  translation_active cs eff = false ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists fault suffix,
    scalar_exact_board_translated_load_access_fault_body sys h va fault w (hart_tlb h)
      (fun data devices => data = suffix /\ devices = suffix).
Proof.
  intros cs priv eff Halign Hrange Hbare Hpaging Hsatp Hlegal.
  set (tlb := hart_tlb h).
  set (mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)).
  assert (Htranslate : translate_addr_direct cfg cs tlb priv AccLoad va [] (TransOk va tlb)).
  { now apply TransDirect_Bare. }
  assert (Hpaired : exists fault suffix,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w suffix
      (LoadFault ExcLoadAccessFault fault tlb) /\
    bus_txns_step bus suffix sys sys /\ board_mmio_trace board suffix = suffix /\
    forall body,
      ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0 ->
      ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) body =
        scalar_exact_board_pma_regions 0x80000000 ->
      R_pmp cs body ->
      exists trace, sail_run (sail_scalar_physical_effects board)
        (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
          (ST.Physaddr va) (width_bytes_Z w) false false false)
        (body, mem) (Values.Err (ST.Physaddr fault, ST.E_Load_Access_Fault tt))
        (body, mem) trace).
  { destruct (scalar_exact_board_sig_misaligned_load_cases cs priv va w Halign)
      as [Hreject | (Hw & Hva & Hallow)].
    - pose proof (scalar_exact_board_translated_sig_misaligned_load_first_fault_source
        va va w cs priv tlb tlb [] sys sys Halign Hrange Hreject Htranslate
        (BusTxns_Nil _ _)) as (Hload & Hbus & Hprojection).
      exists va. eexists. split; [exact Hload|]. split; [exact Hbus|].
      split; [exact Hprojection|].
      intros body Hhartid Hregions Hpmp.
      exact (scalar_exact_board_sig_misaligned_load_first_fault_physical
        va w cs eff sys body Hrange Halign Hreject Hhartid Hregions Hpmp Hlegal).
    - subst va w.
      assert (Hplan : scalar_virtual_ranges (translation_active cs eff)
        scalar_sig_platform_load_pa W8 = [(scalar_sig_platform_load_pa, 8%nat)]).
      { now rewrite Hbare. }
      pose proof (scalar_exact_board_translated_sig_platform_split_load_source
        scalar_sig_platform_load_pa cs priv tlb tlb [] sys sys Halign Hplan Htranslate Hallow
        (BusTxns_Nil _ _)) as (Hload & Hbus & Hprojection).
      exists scalar_sig_platform_split_high_pa. eexists.
      split; [exact Hload|]. split; [exact Hbus|]. split; [exact Hprojection|].
      intros body Hhartid Hregions Hpmp.
      destruct (pmp_check (csr_pmp cs) eff scalar_sig_platform_split_high_pa W4 AccLoad) eqn:Hafter.
      + exact (scalar_exact_board_sig_platform_split_load_device_fault_physical
          cs eff sys body Hhartid Hregions Hpmp Hlegal Hallow Hafter).
      + exact (scalar_exact_board_sig_platform_split_load_pmp_fault_physical
          cs eff sys body Hhartid Hregions Hpmp Hlegal Hallow Hafter). }
  destruct Hpaired as (fault & suffix & Hload & Hbus & Hprojection & Hphysical).
  exists fault, suffix.
  intros body Hhart Hcache Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  destruct (Hphysical body Hhartid Hregions (R_hart_pmp _ _ Hhart)) as (tread & Hread).
  pose proof (scalar_paging_registers_from_hart h body eff Hhart Hpaging Hsatp) as Hprofile.
  pose proof (proj1 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
    tlb va w suffix (LoadFault ExcLoadAccessFault fault tlb) eq_refl Halign) Hload) as Hsource.
  change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w) suffix
    (LoadFault ExcLoadAccessFault fault tlb)) in Hsource.
  rewrite Hbare in Hsource.
  destruct (scalar_exact_board_bare_single_fragment_load_physical_fault 0x80000000
    cs priv tlb body (sys_rom sys) (sys_ram sys) va fault w suffix tread
    Halign Hprofile Hbare Hsource Hread) as (trace & _ & Hvirtual).
  exists body, suffix, suffix, trace.
  split; [split; reflexivity|]. split; [exact Hvirtual|].
  split; [exact Hload|]. split; [exact Hbus|]. split; [exact Hprojection|].
  replace (set_tlb h tlb) with h by (unfold tlb; destruct h; reflexivity).
  exact (conj Hhart (conj Hcache (fun _ _ => eq_refl))).
Qed.

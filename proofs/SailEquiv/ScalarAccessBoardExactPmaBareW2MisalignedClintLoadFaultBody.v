(** * Bare misaligned W2 loads into CLINT fault on the first narrow fragment *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  BoardMmioTrace ScalarAccessSourceBoardMacro ScalarAccessSetupPmm ScalarMstatusModePreservation
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan ScalarAccessPointerMask ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaBareLoadDenial ScalarAccessBareTranslation ScalarAccessFaultAddress
  ScalarAccessVirtualRead ScalarAccessSourceGeometry ScalarAccessTrapHandler
  ScalarAccessOrdinaryTrapHandler HartStateEquiv PmpEquiv PCBridge ClockBridge MemComposition
  ScalarAccessAlignedSource ScalarAccessDirectTranslationCache RamChunks ScalarAccessMisalignedRam
  ScalarAccessBoardExactPmaClintApertureMisalignedLoad ScalarAccessBoardExactPmaClintW4MisalignedLoadPhysical
  ScalarAccessBoardExactPmaClintNarrowSplitFirstPmpLoadPhysical
  ScalarAccessBoardExactPmaClintSplitWindowPhysical
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedMisalignedLoad
  ScalarAccessBoardExactPmaClintApertureEdges.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_bare_w2_misaligned_clint_load_fault_body h sys va :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  is_aligned va W2 = false ->
  scalar_clint_window va 2 ->
  translation_active cs eff = false ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists fault suffix,
    scalar_exact_board_translated_load_access_fault_body sys h va fault W2 (hart_tlb h)
      (fun data devices => data = suffix /\ devices = suffix).
Proof.
  intros cs priv eff Halign Hwindow Hbare Hpaging Hsatp Hlegal.
  set (tlb := hart_tlb h).
  set (mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)).
  assert (Hstart : bv_unsigned va < 0x020C0000).
  { unfold scalar_clint_window in Hwindow. lia. }
  assert (Hend : 0x02000000 < bv_unsigned va + width_bytes_Z W2).
  { unfold scalar_clint_window in Hwindow. cbv [width_bytes_Z width_bytes]. lia. }
  destruct (scalar_exact_board_clint_aperture_misaligned_load_fault_trace
    va W2 cs priv tlb sys Hstart Hend Halign Hbare)
    as (fault & suffix & Hload & Hbus & Htrace).
  pose proof (scalar_exact_board_clint_misaligned_load_suffix_projects
    va W2 cs priv sys fault suffix Htrace) as Hprojection.
  exists fault, suffix.
  intros body Hhart Hcache Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  destruct Htrace as [Hedge | chunk txns Hnarrow Htxns | fault' txns Hwidth Hclint8 Huniform Hcases].
  - exfalso.
    unfold scalar_clint_aperture_edge_crossing in Hedge.
    unfold scalar_clint_window in Hwindow.
    cbv [width_bytes_Z width_bytes] in Hedge, Hwindow. lia.
  - subst txns.
    destruct (pmp_check (csr_pmp cs) eff va chunk AccLoad) eqn:Hpmp.
    + unfold eff in Hpmp.
      rewrite Hpmp in Hprojection |- *.
      destruct (scalar_exact_board_clint_split_window_checked_load_fault
        va W2 chunk cs priv tlb sys body Hnarrow Hhartid Hbare Hregions
        (R_hart_pmp _ _ Hhart) Hlegal Hpmp) as (tread & Hread & Hsource & Hbusdata).
      pose proof (scalar_paging_registers_from_hart h body eff Hhart Hpaging Hsatp) as Hprofile.
      pose proof (proj1 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
        tlb va W2 [scalar_clint_window_load_fault_txn va chunk]
        (LoadFault ExcLoadAccessFault va tlb) eq_refl Halign) Hsource) as Hscalar_source.
      change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
        (scalar_virtual_ranges (translation_active cs eff) va W2)
        [scalar_clint_window_load_fault_txn va chunk]
        (LoadFault ExcLoadAccessFault va tlb)) in Hscalar_source.
      rewrite Hbare in Hscalar_source.
      destruct (scalar_exact_board_bare_single_fragment_load_physical_fault 0x80000000
        cs priv tlb body (sys_rom sys) (sys_ram sys) va va W2
        [scalar_clint_window_load_fault_txn va chunk] tread
        Halign Hprofile Hbare Hscalar_source Hread) as (tread' & Hvirtual).
      exists body, [scalar_clint_window_load_fault_txn va chunk],
        [scalar_clint_window_load_fault_txn va chunk], tread'.
      split; [split; reflexivity|]. split.
      * assert (Hctx : scalar_address_exception_context (ST.E_Load_Access_Fault tt) va =
          scalar_fault_context true false va (Sail.zeros' 5)).
        { unfold scalar_address_exception_context, scalar_fault_context, scalar_fault_type.
          reflexivity. }
        rewrite <- Hctx. exact (proj2 Hvirtual).
      * split; [exact Hsource|].
      split; [exact Hbusdata|]. split; [exact Hprojection|].
      replace (set_tlb h tlb) with h by (unfold tlb; destruct h; reflexivity).
      exact (conj Hhart (conj Hcache (fun _ _ => eq_refl))).
    + destruct (scalar_exact_board_clint_narrow_split_physical_load_first_pmp_fault
        va W2 chunk cs priv tlb sys body Hnarrow Hbare Hregions
        (R_hart_pmp _ _ Hhart) Hlegal Hpmp) as (tread & Hread & Hsource).
      unfold eff in Hpmp.
      rewrite Hpmp in Hprojection |- *.
      rewrite Hpmp in Hbus.
      pose proof (scalar_paging_registers_from_hart h body eff Hhart Hpaging Hsatp) as Hprofile.
      pose proof (proj1 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
        tlb va W2 [] (LoadFault ExcLoadAccessFault va tlb) eq_refl Halign) Hsource) as Hscalar_source.
      change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
        (scalar_virtual_ranges (translation_active cs eff) va W2) []
        (LoadFault ExcLoadAccessFault va tlb)) in Hscalar_source.
      rewrite Hbare in Hscalar_source.
      destruct (scalar_exact_board_bare_single_fragment_load_physical_fault 0x80000000
        cs priv tlb body (sys_rom sys) (sys_ram sys) va va W2 [] tread
        Halign Hprofile Hbare Hscalar_source Hread) as (tread' & Hvirtual).
      exists body, [], [], tread'.
      split; [split; reflexivity|]. split.
      * assert (Hctx : scalar_address_exception_context (ST.E_Load_Access_Fault tt) va =
          scalar_fault_context true false va (Sail.zeros' 5)).
        { unfold scalar_address_exception_context, scalar_fault_context, scalar_fault_type.
          reflexivity. }
        rewrite <- Hctx. exact (proj2 Hvirtual).
      * split; [exact Hsource|].
      split; [exact Hbus|]. split; [exact Hprojection|].
      replace (set_tlb h tlb) with h by (unfold tlb; destruct h; reflexivity).
      exact (conj Hhart (conj Hcache (fun _ _ => eq_refl))).
  - discriminate Hclint8.
Qed.

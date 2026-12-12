(** * Bare misaligned CLINT load traps with exact device transactions *)
From Stdlib Require Import List ZArith Lia.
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
  ScalarAccessBoardExactPmaClintApertureMisalignedLoad
  ScalarAccessBoardExactPmaClintTranslatedMisalignedLoad
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintMisalignedLoadPhysical ScalarAccessBoardExactPmaClintW4MisalignedLoadPhysical.


Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_bare_w4_misaligned_clint_load_fault_body h sys va :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  is_aligned va W4 = false ->
  scalar_clint_window va 4 ->
  translation_active cs eff = false ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists fault suffix,
    scalar_exact_board_translated_load_access_fault_body sys h va fault W4 (hart_tlb h)
      (fun data devices => data = suffix /\ devices = suffix).
Proof.
  intros cs priv eff Halign Hrange Hbare Hpaging Hsatp Hlegal.
  set (tlb := hart_tlb h).
  set (mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)).
  assert (Hstart : bv_unsigned va < 0x020C0000).
  { unfold scalar_clint_window in Hrange. lia. }
  assert (Hend : 0x02000000 < bv_unsigned va + width_bytes_Z W4).
  { unfold scalar_clint_window in Hrange. cbv [width_bytes_Z width_bytes]. lia. }
  destruct (scalar_exact_board_clint_aperture_misaligned_load_fault_trace
    va W4 cs priv tlb sys Hstart Hend Halign Hbare)
    as (fault & suffix & Hload & Hbus & Htrace).
  pose proof (scalar_exact_board_clint_misaligned_load_suffix_projects
    va W4 cs priv sys fault suffix Htrace) as Hprojection.
  exists fault, suffix.
  intros body Hhart Hcache Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  destruct (scalar_exact_board_clint_w4_misaligned_load_fault_physical
    va cs priv tlb sys body fault suffix Hrange Htrace Hhartid Hclint
    Hregions (R_hart_pmp _ _ Hhart) Hlegal) as (tread & Hread).
  pose proof (scalar_paging_registers_from_hart h body eff Hhart Hpaging Hsatp) as Hprofile.
  pose proof (proj1 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
    tlb va W4 suffix (LoadFault ExcLoadAccessFault fault tlb) eq_refl Halign) Hload) as Hsource.
  change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va W4) suffix
    (LoadFault ExcLoadAccessFault fault tlb)) in Hsource.
  rewrite Hbare in Hsource.
  destruct (scalar_exact_board_bare_single_fragment_load_physical_fault 0x80000000
    cs priv tlb body (sys_rom sys) (sys_ram sys) va fault W4 suffix tread
    Halign Hprofile Hbare Hsource Hread) as (trace & _ & Hvirtual).
  exists body, suffix, suffix, trace.
  split; [split; reflexivity|]. split; [exact Hvirtual|].
  split; [exact Hload|]. split; [exact Hbus|]. split; [exact Hprojection|].
  replace (set_tlb h tlb) with h by (unfold tlb; destruct h; reflexivity).
  exact (conj Hhart (conj Hcache (fun _ _ => eq_refl))).
Qed.

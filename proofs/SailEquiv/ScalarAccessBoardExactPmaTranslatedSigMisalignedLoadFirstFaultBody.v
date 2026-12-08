(** * Adapt a translated misaligned SIG first-request fault to exact load trapping *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  BoardMmioTrace ScalarAccessSourceBoardMacro ScalarAccessSetupPmm ScalarMstatusModePreservation
  ScalarAccessSourceGeometry ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan ScalarAccessPointerMask ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaDataWalkRouteTotal ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaTranslatedSigMisalignedLoadFirstFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_translated_sig_misaligned_load_first_fault_body
    h sys va pa w walk tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let chunk := scalar_uniform_width pa (width_bytes w) in
  let allow := pmp_check (csr_pmp cs) eff pa chunk AccLoad in
  let suffix := if allow then [scalar_sig_load_rejected_txn pa chunk] else [] in
  is_aligned va w = false ->
  range_contains sail_sig_base sail_sig_size pa w = true ->
  (allow = true -> scalar_sig_load_register_rejected pa chunk) ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  scalar_source_single_hart sys ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_load_access_fault_body sys h va va w tlb'
    (fun data devices => data = walk ++ suffix /\ devices = suffix).
Proof.
  intros cs priv tlb eff ram chunk allow suffix Halign Hrange Hreject Hactive Hsource Hsingle Hram
    Hpaging Hsatp Hlegal.
  intros body Hhart Hcache Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  pose proof (scalar_exact_board_data_walk_route cs priv tlb va AccLoad sys walk
    (TransOk pa tlb') Hsingle Hsource Hram)
    as (_ & Hroute & Hempty).
  destruct (scalar_exact_board_sig_misaligned_load_first_fault_from_walk
    h sys body va pa w walk tlb' Halign Hrange Hreject Hactive Hsource Hram Hroute Hhart Hcache Hpaging Hsatp
    Hhartid Hregions Hhtif (fun _ => Huser) Hsse Hpbmt Hlegal)
    as (translated & ttrans & tread & _ & _ & Hread & Hload & Hbus & Hdevice &
      Hrelated & Hcache' & Hframe).
  exists translated, (walk ++ suffix), suffix, tread.
  split; [split; reflexivity|].
  exact (conj Hread (conj Hload (conj Hbus (conj Hdevice
    (conj Hrelated (conj Hcache' Hframe)))))).
Qed.

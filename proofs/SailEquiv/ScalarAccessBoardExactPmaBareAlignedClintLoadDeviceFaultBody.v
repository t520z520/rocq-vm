(** * Adapt a translated aligned CLINT device rejection to exact load trapping *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  BoardMmioTrace ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaClintAlignedLoadDeviceVirtual ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaTranslatedMmioProjection HartStateEquiv PmpEquiv ScalarAccessDirectTranslationCache.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.


Theorem scalar_exact_board_bare_aligned_clint_load_device_fault_body h sys va w :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  scalar_clint_aligned_wide_load_device_scope va w ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff va w AccLoad = true ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_load_access_fault_body sys h va va w tlb
    (fun data devices =>
      data = [(BusLoad va w RData, BusFault)] /\ devices = [(BusLoad va w RData, BusFault)]).
Proof.
  intros cs priv tlb eff Hscope Hbare Hallow Hpaging Hsatp Hlegal
    body Hhart Hcache Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  pose proof (scalar_paging_registers_from_hart h body eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (scalar_exact_board_clint_aligned_virtual_load_device_fault va w cs priv tlb sys body
    Hscope Hhartid Hprofile Hbare Hregions (R_hart_pmp _ _ Hhart) Hlegal Hallow)
    as (tread & Hread & Hload & Hbus).
  destruct Hscope as (_ & Hwindow & _).
  set (txn := (BusLoad va w RData, BusFault)).
  exists body, [txn], [txn], tread.
  split; [split; reflexivity|].
  split; [exact Hread|]. split; [exact Hload|]. split; [exact Hbus|].
  split; [exact (scalar_exact_board_clint_singleton_load_projection va w BusFault Hwindow)|].
  replace (set_tlb h tlb) with h by (unfold tlb; destruct h; reflexivity).
  exact (conj Hhart (conj Hcache (fun _ _ => eq_refl))).
Qed.

(** * A misaligned native load within SIG always faults after translation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformSplitLoadSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformSplitLoadGeometry
  ScalarAccessBoardExactPmaTranslatedSigMisalignedLoadCases
  ScalarAccessBoardExactPmaTranslatedSigMisalignedLoadFirstFaultSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_sig_misaligned_load_total_source
    va pa w cs priv tlb tlb' walk sys sys' :
  let eff := effective_priv cs priv AccLoad in
  let chunk := scalar_uniform_width pa (width_bytes w) in
  let allow := pmp_check (csr_pmp cs) eff pa chunk AccLoad in
  let high := scalar_sig_platform_split_high_pa in
  is_aligned va w = false ->
  range_contains sail_sig_base sail_sig_size pa w = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys' ->
  exists fault suffix,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w
      (walk ++ suffix) (LoadFault ExcLoadAccessFault fault tlb') /\
    bus_txns_step bus (walk ++ suffix) sys sys' /\
    board_mmio_trace board suffix = suffix /\
    ((fault = va /\ suffix = if allow then [scalar_sig_load_rejected_txn pa chunk] else []) \/
     (w = W8 /\ pa = scalar_sig_platform_load_pa /\ allow = true /\
      fault = bv_add_Z va 4 /\
      suffix = scalar_sig_platform_split_load_suffix (pmp_check (csr_pmp cs) eff high W4 AccLoad))).
Proof.
  intros eff chunk allow high Halign Hrange Htranslate Hwalk.
  pose proof (scalar_exact_board_translated_alignment_eq cs priv AccLoad tlb va walk pa tlb' w
    Htranslate) as Halignment.
  rewrite Halign in Halignment.
  destruct (scalar_exact_board_sig_misaligned_load_cases cs priv pa w Halignment) as
    [Hfirst | (Hw & Hpa & Hallow)].
  - destruct (scalar_exact_board_translated_sig_misaligned_load_first_fault_source
      va pa w cs priv tlb tlb' walk sys sys' Halign Hrange Hfirst Htranslate Hwalk)
      as (Hload & Hbus & Hmmio).
    exists va, (if allow then [scalar_sig_load_rejected_txn pa chunk] else []).
    exact (conj Hload (conj Hbus (conj Hmmio (or_introl (conj eq_refl eq_refl))))).
  - subst w pa.
    destruct (scalar_exact_board_translated_sig_platform_split_load_geometry
      cs priv tlb va walk tlb' Htranslate) as (_ & Hplan).
    destruct (scalar_exact_board_translated_sig_platform_split_load_source va cs priv tlb
      tlb' walk sys sys' Halign (Hplan _) Htranslate Hallow Hwalk) as (Hload & Hbus & Hmmio).
    exists (bv_add_Z va 4),
      (scalar_sig_platform_split_load_suffix (pmp_check (csr_pmp cs) eff high W4 AccLoad)).
    exact (conj Hload (conj Hbus (conj Hmmio
      (or_intror (conj eq_refl (conj eq_refl (conj Hallow (conj eq_refl eq_refl)))))))).
Qed.

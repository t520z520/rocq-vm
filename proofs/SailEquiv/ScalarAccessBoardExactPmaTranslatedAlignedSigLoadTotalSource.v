(** * Complete aligned SIG source read after a successful translation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace ScalarAccessAlignedPmpDenial
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadSource
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadCases.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Definition scalar_sig_load_bus_response pa w : BusResp :=
  fst (sail_sig_transaction (BusLoad pa w RData) init_sail_sig_state).

Theorem scalar_exact_board_translated_aligned_sig_load_total_source
    va pa w cs priv tlb tlb' walk sys sys' :
  let allow := pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa w AccLoad in
  let response := scalar_sig_load_bus_response pa w in
  let suffix := if allow then [(BusLoad pa w RData, response)] else [] in
  let result := if allow then
    match response with
    | BusOk value => LoadOk (word_to_le_bytes w value) tlb'
    | BusFault => LoadFault ExcLoadAccessFault va tlb'
    end
    else LoadFault ExcLoadAccessFault va tlb' in
  is_aligned va w = true ->
  range_contains sail_sig_base sail_sig_size pa w = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys' ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w (walk ++ suffix) result /\
  bus_txns_step bus (walk ++ suffix) sys sys' /\
  board_mmio_trace board suffix = suffix.
Proof.
  cbv beta iota zeta.
  intros Halign Hrange Htranslate Hwalk.
  pose proof (scalar_exact_board_sig_load_aperture_cases cs priv pa w) as Hcase.
  cbv beta iota zeta in Hcase.
  destruct Hcase as [Hdeny | [Hallow Hregister]].
  - rewrite Hdeny, app_nil_r. split; [|exact (conj Hwalk eq_refl)].
    exact (scalar_aligned_load_pmp_denied_source translate_addr_direct cfg cs priv [] tlb tlb'
      va pa w walk Halign Htranslate Hdeny).
  - rewrite Hallow.
    destruct Hregister as [Hw Hpa | Hw Hpa | Hreject].
    + subst w pa.
      pose proof (scalar_exact_board_translated_aligned_sig_load_source va cs priv tlb tlb'
        walk sys sys' Halign Htranslate Hwalk) as Hsource.
      cbv beta iota zeta in Hsource. rewrite Hallow in Hsource.
      exact Hsource.
    + subst w pa.
      pose proof (scalar_exact_board_translated_aligned_sig_platform_load_source va cs priv tlb tlb'
        walk sys sys' Halign Htranslate Hwalk) as Hsource.
      cbv beta iota zeta in Hsource. rewrite Hallow in Hsource.
      exact Hsource.
    + unfold scalar_sig_load_bus_response.
      rewrite (scalar_sig_load_rejected_bus_transaction pa w _ Hreject).
      pose proof (scalar_exact_board_translated_aligned_sig_load_device_fault_source va pa w
        cs priv tlb tlb' walk sys sys' Halign Hrange Hreject Htranslate Hwalk) as Hsource.
      cbv beta iota zeta in Hsource. rewrite Hallow in Hsource.
      exact Hsource.
Qed.

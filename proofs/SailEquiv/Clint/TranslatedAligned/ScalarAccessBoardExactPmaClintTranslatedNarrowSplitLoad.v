(** * Paged CLINT loads rejected at the first W1 or W2 chunk *)
From Stdlib Require Import List ZArith Lia.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintSplitWindowSource
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedMisalignedLoadFirstSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_narrow_split_load_fault
    va pa w chunk cs priv tlb tlb' walk sys sys' :
  let eff := effective_priv cs priv AccLoad in
  let suffix := if pmp_check (csr_pmp cs) eff pa chunk AccLoad
    then [scalar_clint_window_load_fault_txn pa chunk] else [] in
  scalar_clint_window_narrow_split pa w chunk ->
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, width_bytes w)] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys' ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w (walk ++ suffix)
    (LoadFault ExcLoadAccessFault va tlb') /\
  bus_txns_step bus suffix sys' sys' /\
  bus_txns_step bus (walk ++ suffix) sys sys'.
Proof.
  intros eff suffix Hscope Hva Hactive Hplan Htranslate Hwalk.
  pose proof Hscope as (Hw & Hchunk & Hwindow & _ & Huniform).
  unfold suffix. rewrite <- Huniform.
  eapply scalar_clint_translated_first_load_access_fault with (rest := []).
  - exact Hva.
  - exact Hactive.
  - exact Hplan.
  - exact Htranslate.
  - exact Hwindow.
  - rewrite Huniform.
    destruct Hw as [-> | [-> | ->]]; destruct Hchunk as [-> | ->]; cbv [width_bytes]; lia.
  - apply scalar_clint_window_split_native.
  - rewrite Huniform. intros _.
    apply (proj2 (scalar_clint_window_native_register_rejection pa chunk
      (scalar_clint_window_split_first_range pa w chunk Hscope))).
    destruct Hchunk as [-> | ->]; exact I.
  - exact Hwalk.
Qed.

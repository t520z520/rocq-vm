(** * A denied PMP check prevents every store in a narrow CLINT split *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintSplitWindowSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_clint_narrow_split_source_store_pmp_fault
    pa w chunk denied (source : word64) cs priv tlb :
  let fault := bv_add_Z pa (Z.of_nat denied * width_bytes_Z chunk) in
  let eff := effective_priv cs priv AccStore in
  scalar_clint_window_narrow_split pa w chunk ->
  (denied < scalar_clint_window_split_count w chunk)%nat ->
  translation_active cs eff = false ->
  (forall i, (i < denied)%nat ->
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (Z.of_nat i * width_bytes_Z chunk)) chunk AccStore = true) ->
  pmp_check (csr_pmp cs) eff fault chunk AccStore = false ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w source)
    [] (StoreFault ExcStoreAccessFault fault [] tlb).
Proof.
  intros fault eff Hscope Hidx Hbare Hbefore Hafter.
  pose proof Hscope as (_ & _ & Hrange & Halign & _).
  assert (Hscan : forall start count, (start <= denied < start + count)%nat ->
    scalar_first_denied
      (map (fun i =>
        let addr := bv_add_Z pa (Z.of_nat i * width_bytes_Z chunk) in
        (addr, chunk, pmp_check (csr_pmp cs) eff addr chunk AccStore)) (seq start count)) =
      Some fault).
  { intros start count. revert start.
    induction count as [|count IH]; intros start Hspan; [lia|].
    cbn [seq map scalar_first_denied].
    destruct (Nat.eq_dec start denied) as [-> | Hne].
    - fold fault. now rewrite Hafter.
    - rewrite Hbefore by lia. apply IH. lia. }
  unfold store_scalar_using. rewrite Halign.
  change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) pa w)
    (word_to_le_bytes w source) [] (StoreFault ExcStoreAccessFault fault [] tlb)).
  rewrite Hbare.
  assert (Hsource : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(pa, width_bytes w)]
    (word_to_le_bytes w source) []
    (StoreFault ExcStoreAccessFault (scalar_fault_address pa pa fault) [] tlb)).
  { eapply ScalarWriteRangesPmpFault with (pa := pa) (attrs := pma_mmio_attrs).
    - now apply TransDirect_Bare.
    - apply scalar_clint_window_pma; [|exact Hrange|now right].
      destruct w; cbv [width_bytes]; lia.
    - cbv zeta. fold eff.
      rewrite (scalar_clint_window_split_checks _ _ _ _ _ _ Hscope).
      apply Hscan. lia. }
  now rewrite scalar_bare_load_chunk_fault_address in Hsource.
Qed.

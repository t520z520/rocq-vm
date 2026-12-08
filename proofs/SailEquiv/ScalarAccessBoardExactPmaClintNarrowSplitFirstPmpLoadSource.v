(** * Source narrow split CLINT loads denied by PMP at the first fragment *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintSplitWindowSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Local Lemma scalar_clint_split_add_zero (pa : paddr) : bv_add_Z pa 0 = pa.
Proof. exact (ScalarAccessBoardExactPmaClintSplitWindowSource.scalar_clint_split_add_zero pa). Qed.

Theorem scalar_exact_board_clint_narrow_split_source_load_first_pmp_fault
    pa w chunk cs priv tlb :
  let eff := effective_priv cs priv AccLoad in
  scalar_clint_window_narrow_split pa w chunk ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa chunk AccLoad = false ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb pa w
    [] (LoadFault ExcLoadAccessFault pa tlb).
Proof.
  intros eff Hscope Hbare Hdeny.
  pose proof Hscope as (_ & _ & Hrange & Halign & _).
  pose proof (scalar_clint_window_narrow_split_count pa w chunk Hscope) as Hcount.
  unfold load_scalar_using. rewrite Halign.
  change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) pa w)
    [] (LoadFault ExcLoadAccessFault pa tlb)).
  rewrite Hbare.
  assert (Hsource : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    [(pa, width_bytes w)] ([] ++ [])
    (LoadFault ExcLoadAccessFault (scalar_fault_address pa pa pa) tlb)).
  { eapply ScalarReadRangesAccessFault with (pa := pa) (attrs := pma_mmio_attrs).
    - now apply TransDirect_Bare.
    - apply scalar_clint_window_pma; [|exact Hrange|now left].
      destruct w; cbv [width_bytes]; lia.
    - now right.
    - change (scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa
        (width_bytes w) pma_mmio_attrs) [] (inr pa)).
      rewrite (scalar_clint_window_split_checks _ _ _ _ _ _ Hscope).
      destruct (scalar_clint_window_split_count w chunk) as [|more]; [lia|].
      cbn [seq map].
      rewrite Z.mul_0_l, scalar_clint_split_add_zero, Hdeny.
      apply ScalarReadDenied. }
  now rewrite scalar_bare_load_chunk_fault_address in Hsource.
Qed.

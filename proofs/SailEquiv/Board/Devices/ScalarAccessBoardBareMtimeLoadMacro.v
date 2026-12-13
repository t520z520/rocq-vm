(** * Bare aligned CLINT mtime load source step *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVMProofs.SailEquiv Require Import ScalarAccessAlignedRange.

Import ListNotations.
Open Scope Z_scope.

Local Definition board_mtime_pa : paddr := Z_to_bv 64 0x0200BFF8.

(** Build the source-side IO load from the aligned, single-fragment rule. The
    caller supplies the actual translation trace and generated-profile PMA/PMP
    decisions; this lemma constructs [load_scalar_using] and the terminal
    CLINT bus transaction. *)
Theorem scalar_bare_mtime_load_chunk translate cfg cs priv tlb st
    (walk : list BusTxn) attrs :
  translate cfg cs tlb priv AccLoad board_mtime_pa walk
    (TransOk board_mtime_pa tlb) ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad)
    board_mtime_pa W8 AccLoad = true ->
  pma_check_access cfg board_mtime_pa W8 AccLoad false false = Some attrs ->
  pma_mem_type attrs = IOMemory ->
  is_aligned board_mtime_pa W8 = true ->
  load_scalar_using translate cfg cs priv [] tlb board_mtime_pa W8
    (walk ++ [(BusLoad board_mtime_pa W8 RData, BusOk (clint_mtime st))])
    (LoadOk (word_to_le_bytes W8 (clint_mtime st)) tlb).
Proof.
  intros Htranslate Hpmp Hpma Hio Haligned.
  unfold load_scalar_using.
  rewrite Haligned, andb_false_r.
  assert (Hsplit : split_access_chunks board_mtime_pa W8 =
    [(board_mtime_pa, W8)]).
  { unfold split_access_chunks, board_mtime_pa. vm_compute. reflexivity. }
  rewrite Hsplit.
  change (load_chunks_using translate cfg cs priv [] tlb
    [(board_mtime_pa, W8)]
    (walk ++ [(BusLoad board_mtime_pa W8 RData, BusOk (clint_mtime st))])
    (LoadOk (word_to_le_bytes W8 (clint_mtime st)) tlb)).
  rewrite <- (app_nil_r (walk ++ [(BusLoad board_mtime_pa W8 RData, BusOk (clint_mtime st))])).
  rewrite <- (app_nil_r (word_to_le_bytes W8 (clint_mtime st))).
  eapply LoadChunks_Step with (txns1 :=
      walk ++ [(BusLoad board_mtime_pa W8 RData, BusOk (clint_mtime st))])
    (txns2 := []) (bs1 := word_to_le_bytes W8 (clint_mtime st))
    (tlb1 := tlb) (res2 := LoadOk [] tlb).
  - eapply LoadChunk_IoOk with (pa := board_mtime_pa) (attrs := attrs)
      (rdata := clint_mtime st).
    + exact Htranslate.
    + exact Hpmp.
    + exact Hpma.
    + exact Hio.
    + reflexivity.
  - constructor.
Qed.

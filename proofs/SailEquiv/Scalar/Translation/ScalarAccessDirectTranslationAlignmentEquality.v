(** * Successful direct translation preserves alignment in both directions *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPagedFetchDirect.

Open Scope Z_scope.

Local Lemma scalar_direct_pte_alignment_eq lvl pte (va : vaddr) w :
  is_aligned (pte_compose_paddr lvl pte va) w = is_aligned va w.
Proof.
  pose proof (scalar_pte_compose_paddr_alignment lvl pte va w) as Hcompose.
  pose proof (bv_unsigned_in_range 64 va) as Hva.
  pose proof (bv_unsigned_in_range 64 (pte_compose_paddr lvl pte va)) as Hpa.
  assert (Hw : 0 < width_bytes_Z w) by (destruct w; reflexivity).
  unfold is_aligned.
  rewrite <- (Z.rem_mod_nonneg (bv_unsigned va) (width_bytes_Z w)) by lia.
  rewrite <- (Z.rem_mod_nonneg (bv_unsigned (pte_compose_paddr lvl pte va))
    (width_bytes_Z w)) by lia.
  now rewrite Hcompose.
Qed.

Lemma scalar_direct_translation_alignment_eq cfg cs tlb priv access va walk pa tlb' w :
  translate_addr_direct cfg cs tlb priv access va walk (TransOk pa tlb') ->
  is_aligned pa w = is_aligned va w.
Proof.
  intro Htranslate. inversion Htranslate; subst; try reflexivity.
  all: apply scalar_direct_pte_alignment_eq.
Qed.

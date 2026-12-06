(** * Successful address translation preserves scalar alignment *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPagedFetchDirect.

Open Scope Z_scope.

Local Lemma scalar_is_aligned_remainder pa w :
  is_aligned pa w = true -> Z.rem (bv_unsigned pa) (width_bytes_Z w) = 0.
Proof.
  unfold is_aligned. intro H. apply bool_decide_eq_true_1 in H.
  rewrite Z.rem_mod_nonneg
    by (pose proof (bv_unsigned_in_range 64 pa); destruct w;
        cbv [width_bytes_Z width_bytes]; lia).
  exact H.
Qed.

Lemma scalar_pte_compose_preserves_alignment lvl pte (va : vaddr) w :
  is_aligned va w = true ->
  is_aligned (pte_compose_paddr lvl pte va) w = true.
Proof.
  intro Haligned.
  assert (Hrem : Z.rem (bv_unsigned va) (width_bytes_Z w) = 0)
    by (now apply scalar_is_aligned_remainder).
  pose proof (scalar_pte_compose_paddr_alignment lvl pte va w) as Hcompose.
  unfold is_aligned. apply bool_decide_true.
  rewrite <- Z.rem_mod_nonneg
    by (pose proof (bv_unsigned_in_range 64 (pte_compose_paddr lvl pte va));
        destruct w; cbv [width_bytes_Z width_bytes]; lia).
  now rewrite Hcompose.
Qed.

(** Bare translation is identity. TLB hits and successful page walks compose
    the PTE physical page with the original virtual page offset. *)
Theorem translate_addr_success_preserves_alignment cfg cs tlb priv acc va walk pa tlb' w :
  translate_addr cfg cs tlb priv acc va walk (TransOk pa tlb') ->
  is_aligned va w = true ->
  is_aligned pa w = true.
Proof.
  intros Htranslate Haligned.
  inversion Htranslate; subst; try assumption.
  all: eapply scalar_pte_compose_preserves_alignment; eassumption.
Qed.

Theorem translate_addr_direct_success_preserves_alignment cfg cs tlb priv acc va walk pa tlb' w :
  translate_addr_direct cfg cs tlb priv acc va walk (TransOk pa tlb') ->
  is_aligned va w = true ->
  is_aligned pa w = true.
Proof.
  intros Htranslate Haligned.
  inversion Htranslate; subst; try assumption.
  all: eapply scalar_pte_compose_preserves_alignment; eassumption.
Qed.

(** A reusable wrapper for caller-selected translation relations which refine
    either of the source relations above. *)
Theorem translate_refinement_preserves_alignment translate cfg cs tlb priv acc va
    walk pa tlb' w :
  (translate cfg cs tlb priv acc va walk (TransOk pa tlb') ->
    translate_addr cfg cs tlb priv acc va walk (TransOk pa tlb')) ->
  translate cfg cs tlb priv acc va walk (TransOk pa tlb') ->
  is_aligned va w = true ->
  is_aligned pa w = true.
Proof.
  intros Hrefines Htranslate Haligned.
  eapply translate_addr_success_preserves_alignment; eauto.
Qed.

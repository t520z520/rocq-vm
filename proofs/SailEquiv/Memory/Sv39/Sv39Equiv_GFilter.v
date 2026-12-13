From Stdlib Require Import ZArith Bool.
From stdpp Require Import gmap sets.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Sv39.

Open Scope Z_scope.

(** The cached [tlb_global] bit is effective G, accumulated across the
    page-table walk. It can therefore be true while the cached leaf PTE's
    own G bit is false. Such entries match independently of the current ASID. *)
Lemma sv39_effective_global_hit_asid_independent e asid1 asid2 va :
  tlb_global e = true ->
  tlb_entry_matches_va e asid1 va = tlb_entry_matches_va e asid2 va.
Proof.
  intros Hglobal. unfold tlb_entry_matches_va.
  rewrite Hglobal. cbn. reflexivity.
Qed.

(** An ASID-scoped, address-selective SFENCE.VMA retains an entry whose
    effective G bit is set, even when its leaf PTE has G clear. *)
Lemma sv39_asid_sfence_preserves_inherited_global e asid va tlb :
  tlb_global e = true ->
  e ∈ tlb ->
  e ∈ sfence_vma_filter (Some va) (Some asid) tlb.
Proof.
  intros Hglobal Hin.
  unfold sfence_vma_filter. rewrite elem_of_filter. split; [|exact Hin].
  cbn. rewrite Hglobal. cbn. reflexivity.
Qed.

(** In contrast, an all-ASID flush still removes the global entry when its
    address selector matches. The hit premise gives exactly that VPN match. *)
Lemma sv39_all_asid_sfence_drops_inherited_global_address e va tlb :
  tlb_global e = true ->
  tlb_entry_matches_va e (tlb_asid e) va = true ->
  e ∉ sfence_vma_filter (Some va) None tlb.
Proof.
  intros Hglobal Hhit Hin.
  unfold sfence_vma_filter in Hin. rewrite elem_of_filter in Hin.
  destruct Hin as [Hkeep _].
  unfold tlb_entry_matches_va in Hhit.
  rewrite Hglobal in Hhit. cbn in Hhit.
  destruct (tlb_level e); cbn in Hhit, Hkeep; rewrite Hhit in Hkeep; contradiction.
Qed.

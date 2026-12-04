From Stdlib Require Import List ZArith Bool.
From stdpp Require Import gmap sets bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import Sv39EquivWalkBody Sv39EquivAdFault.

Import ListNotations.
Open Scope Z_scope.

Local Lemma sv39_forced_ad_bit pte i :
  bv_bit (sv39_pte_with_ad pte) i =
  (bv_bit pte i || bv_bit (Z_to_bv 64 0xc0) i)%bool.
Proof.
  unfold sv39_pte_with_ad, bv_bit. now rewrite bv_or_unsigned, Z.lor_spec.
Qed.

(** The RocqVM predicate combines the ordinary permission check with the
    Svade A/D check. Setting A and D isolates the ordinary permissions. *)
Lemma sv39_pte_check_perm_factors_ad cs priv access pte :
  pte_check_perm cs priv access pte =
  (pte_check_perm cs priv access (sv39_pte_with_ad pte) &&
   (pte_A pte && match access with AccStore | AccAMO => pte_D pte | _ => true end))%bool.
Proof.
  unfold pte_check_perm, pte_U, pte_R, pte_W, pte_X, pte_A, pte_D.
  rewrite !sv39_forced_ad_bit.
  change (bv_bit (Z_to_bv 64 0xc0) 1) with false.
  change (bv_bit (Z_to_bv 64 0xc0) 2) with false.
  change (bv_bit (Z_to_bv 64 0xc0) 3) with false.
  change (bv_bit (Z_to_bv 64 0xc0) 4) with false.
  change (bv_bit (Z_to_bv 64 0xc0) 6) with true.
  change (bv_bit (Z_to_bv 64 0xc0) 7) with true.
  rewrite !orb_false_r, !orb_true_r.
  destruct priv, access; cbn beta iota; now rewrite !andb_true_r.
Qed.

Corollary sv39_cached_pte_denied_cases cs priv vm_access access pte :
  sv39_permission_access vm_access access ->
  pte_check_perm cs priv vm_access pte = false <->
  pte_check_perm cs priv vm_access (sv39_pte_with_ad pte) = false \/
  sv39_ad_missing vm_access pte.
Proof.
  intro Haccess.
  rewrite sv39_pte_check_perm_factors_ad, andb_false_iff.
  destruct Haccess; unfold sv39_ad_missing; cbn beta iota;
    rewrite ?andb_true_r, ?andb_false_iff; intuition discriminate.
Qed.

Local Lemma sv39_walk_page_fault_reads_pte cfg cs priv access va level table :
  ~ sv39_ptw cfg cs priv access va level table [] None (Some (page_fault_exc access)).
Proof.
  intro Hwalk. inversion Hwalk; subst. destruct access; discriminate.
Qed.

(** At a canonical address with translation active, a page fault with no
    PTE reads must have a matching denied cached entry. A root walk blocked
    by PMP/PMA can also have an empty trace, but yields an access fault. *)
Theorem sv39_translate_cached_page_fault_iff cfg cs tlb priv access va :
  let eff := effective_priv cs priv access in
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  (translate_addr cfg cs tlb priv access va [] (TransFault (page_fault_exc access)) <->
   exists e, e ∈ tlb /\
     tlb_entry_matches_va e (satp_asid (csr_satp cs)) va = true /\
     pte_check_perm cs eff access (tlb_pte e) = false).
Proof.
  intros eff Hactive Hcanonical. split.
  - intro Htrans. inversion Htrans; subst; try congruence.
    + eauto.
    + exfalso. eapply sv39_walk_page_fault_reads_pte; eassumption.
  - intros [e [Hin [Hmatch Hdeny]]].
    eapply Trans_TlbHitFault; eassumption.
Qed.

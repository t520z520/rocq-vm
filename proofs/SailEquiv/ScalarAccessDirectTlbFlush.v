(** * Exact direct-cache correspondence across generated S-stage flush *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  Sv39EquivPteRead Sv39EquivWalkRun Sv39EquivTlbFill Sv39EquivTlbHit
  Sv39EquivTlbInvariant Sv39EquivTlbFlush Sv39EquivTlbFlushTag Sv39EquivTlbFlushVa
  DirectTlbInvariant ScalarAccessDirectTlbFill ScalarAccessDirectTlbLookup
  ScalarAccessDirectTranslationCache.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

Local Lemma scalar_direct_flush_retains_entry tlb asid address e sent :
  (forall va, address = Some va -> sv39_va_canonical va = true) ->
  R_sv39_tlb_hit_entry e sent ->
  (e ∈ sfence_vma_filter address asid tlb <->
   e ∈ tlb /\ Sail.flush_TLB_Entry sent asid None address ST.S_Stage = false).
Proof.
  intros Hcanon Hrel.
  pose proof (sv39_tlb_hit_lookup _ _ Hrel) as Hlookup.
  pose proof (sv39_tlb_hit_global _ _ Hrel) as Hglobal.
  destruct address as [va|].
  - rewrite (sail_sv39_flush_va_matches e sent asid va Hlookup (Hcanon va eq_refl)),
      Hglobal, sv39_flush_va_filter_entry, negb_true_iff.
    tauto.
  - unfold Sail.flush_TLB_Entry, sfence_vma_filter.
    rewrite (sv39_tlb_stage _ _ Hlookup), (sv39_tlb_asid _ _ Hlookup), Hglobal.
    rewrite elem_of_filter, Is_true_true, negb_true_iff.
    assert (Htest : forall a, @eq_vec 16 (tlb_asid e) a = bool_decide (tlb_asid e = a)).
    { intro a. apply Bool.eq_true_iff_eq.
      now rewrite eq_vec_true_iff, bool_decide_eq_true. }
    destruct asid as [a|]; cbn beta iota zeta;
      rewrite ?Htest, ?(andb_comm (negb (tlb_global e))); tauto.
Qed.

Theorem scalar_direct_cache_flush_preserves_relation asid address tlb s :
  (forall va, address = Some va -> sv39_va_canonical va = true) ->
  R_scalar_direct_translation_cache tlb s ->
  R_scalar_direct_translation_cache (sfence_vma_filter address asid tlb)
    (sail_sv39_flush_regs asid address s).
Proof.
  intros Hcanon [Hvalid Hslots Hcovers Hunique Hpure]. constructor.
  - destruct address as [va|].
    + apply sv39_flush_va_preserves_tlb; [now apply Hcanon|exact Hvalid].
    + now apply sv39_flush_all_va_preserves_tlb.
  - intros slot sent Hrange Hread Hstage.
    destruct (sail_sv39_flush_survivor asid address s slot sent Hrange Hread) as [Hold Hkeep].
    destruct (Hslots slot sent Hrange Hold Hstage) as (e & Hin & Hentry & Hslot).
    exists e. split; [|auto].
    apply (proj2 (scalar_direct_flush_retains_entry tlb asid address e sent Hcanon Hentry)).
    now split.
  - intros e Hin.
    pose proof (tlb_sfence_is_subset _ _ _ _ Hin) as Hold.
    destruct (Hcovers e Hold) as (sent & Hread & Hentry).
    destruct (proj1 (scalar_direct_flush_retains_entry tlb asid address e sent Hcanon Hentry) Hin)
      as [_ Hkeep].
    assert (Hbounds : 0 <= tlb_entry_slot e < 64).
    { unfold tlb_entry_slot. rewrite tlb_slot_index_sail_hash. apply sv39_tlb_hash_bounds. }
    exists sent. split; [|exact Hentry].
    rewrite sail_sv39_flush_slots by exact Hbounds.
    unfold Sv39EquivTlbFlush.flush_reg. rewrite Hread.
    unfold sail_sv39_tlb_keep. now rewrite Hkeep.
  - now apply tlb_slot_unique_sfence.
  - intros slot sent Hrange Hread.
    destruct (sail_sv39_flush_survivor asid address s slot sent Hrange Hread) as [Hold _].
    exact (Hpure slot sent Hrange Hold).
Qed.

Theorem scalar_direct_cache_flush_agrees base size asid address tlb s ram :
  (forall va, address = Some va -> sv39_va_canonical va = true) ->
  R_scalar_direct_translation_cache tlb s ->
  exists tr,
    sail_run (registers_and_pte_reads base size) (Sail.flush_TLB asid None address ST.S_Stage)
      (s, ram) tt (sail_sv39_flush_regs asid address s, ram) tr /\
    ptw_read_txns base size tr = [] /\
    R_scalar_direct_translation_cache (sfence_vma_filter address asid tlb)
      (sail_sv39_flush_regs asid address s).
Proof.
  intros Hcanon Hrel.
  destruct (sail_sv39_flush_run base size asid address s ram) as (tr & Hrun & Htrace).
  exists tr. split; [exact Hrun|]. split; [exact Htrace|].
  now apply scalar_direct_cache_flush_preserves_relation.
Qed.

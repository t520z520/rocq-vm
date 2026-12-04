From Stdlib Require Import ZArith Bool.
From stdpp Require Import gmap sets.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge Sv39EquivTlbFill Sv39EquivTlbHit
  Sv39EquivTranslateFault Sv39EquivTranslateHit.

Open Scope Z_scope.

(** The hash can select an occupied slot for which the full Sail tag
    check fails. The translation then follows the page-table walk path. *)
Lemma sail_sv39_tlb_misses_occupied s sent asid vmid (vpn : mword 27) :
  vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
    (Sail.tlb_hash 39 vpn ST.S_Stage) = Some sent ->
  Sail.match_TLB_Entry sent asid vmid (@Sail.sign_extend' 27 47 vpn) ST.S_Stage = false ->
  s_stage_tlb_misses s asid vmid vpn.
Proof.
  intros Hslot Hmatch. unfold s_stage_tlb_misses. now rewrite Hslot.
Qed.

Theorem sail_sv39_tlb_misses_agrees s e sent asid vmid va :
  R_sv39_tlb_entry e sent ->
  (ST.TLB_Entry_global sent = pte_G (tlb_pte e) \/ tlb_asid e = asid) ->
  vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
    (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage) = Some sent ->
  tlb_entry_matches_va e asid va = false ->
  s_stage_tlb_misses s asid vmid (va_vpn va).
Proof.
  intros Hentry Hglobal Hslot Hmatch.
  eapply sail_sv39_tlb_misses_occupied; [exact Hslot |].
  now rewrite (sail_sv39_tlb_match_agrees e sent asid vmid va Hentry Hglobal).
Qed.

Corollary sail_sv39_tlb_misses_from_no_match s (tlb : TlbState) e sent asid vmid va :
  (forall entry, entry ∈ tlb -> tlb_entry_matches_va entry asid va = false) ->
  e ∈ tlb ->
  R_sv39_tlb_entry e sent ->
  (ST.TLB_Entry_global sent = pte_G (tlb_pte e) \/ tlb_asid e = asid) ->
  vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
    (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage) = Some sent ->
  s_stage_tlb_misses s asid vmid (va_vpn va).
Proof.
  intros Hnone Hin Hentry Hglobal Hslot.
  eapply sail_sv39_tlb_misses_agrees; [exact Hentry | exact Hglobal | exact Hslot |].
  now apply Hnone.
Qed.

Local Lemma s_stage_mismatch sent asid vmid (vpn : mword 27) :
  ST.TLB_Entry_stage sent <> ST.S_Stage ->
  Sail.match_TLB_Entry sent asid vmid (@Sail.sign_extend' 27 47 vpn) ST.S_Stage = false.
Proof.
  intro Hstage. unfold Sail.match_TLB_Entry.
  destruct (ST.TLB_Entry_stage sent); [contradiction | |];
    cbn beta iota zeta;
    lazymatch goal with
    | |- andb _ (andb _ ?stage_matches) = false =>
      assert (Htest : stage_matches = false) by reflexivity;
      now rewrite Htest, !andb_false_r
    end.
Qed.

(** The TLB relation supplies the matching RocqVM witness for an occupied
    S-stage slot. Global-bit compatibility is needed only for that slot. *)
Theorem sail_sv39_related_tlb_misses_from_no_match s (tlb : TlbState) asid vmid va :
  R_sv39_tlb tlb s ->
  (forall e, e ∈ tlb -> tlb_entry_matches_va e asid va = false) ->
  (forall e sent,
    vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
      (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage) = Some sent ->
    e ∈ tlb -> R_sv39_tlb_hit_entry e sent ->
    ST.TLB_Entry_global sent = pte_G (tlb_pte e) \/ tlb_asid e = asid) ->
  s_stage_tlb_misses s asid vmid (va_vpn va).
Proof.
  intros Hrel Hnone Hglobal.
  destruct (vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
    (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage)) as [sent |] eqn:Hslot.
  - destruct (ST.TLB_Entry_stage sent) eqn:Hstage.
    + destruct (Hrel _ _ (sv39_tlb_hash_bounds (va_vpn va)) Hslot Hstage)
        as [e [Hin Hentry]].
      eapply sail_sv39_tlb_misses_from_no_match;
        [exact Hnone | exact Hin | exact (sv39_tlb_hit_lookup e sent Hentry) |
          exact (Hglobal e sent eq_refl Hin Hentry) | exact Hslot].
    + eapply sail_sv39_tlb_misses_occupied; [exact Hslot |].
      apply s_stage_mismatch. now rewrite Hstage.
    + eapply sail_sv39_tlb_misses_occupied; [exact Hslot |].
      apply s_stage_mismatch. now rewrite Hstage.
  - exact (s_stage_tlb_misses_empty _ _ _ _ Hslot).
Qed.

From Stdlib Require Import List ZArith Bool.
From stdpp Require Import gmap sets.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun Sv39EquivPteRead
  Sv39EquivWalkRun Sv39EquivTlbHit Sv39EquivTranslateHit Sv39EquivTlbInvariant
  Sv39EquivTlbFlush Sv39EquivTlbFlushTag.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

Local Definition flush_va_reg : ST.register := ST.R_vector_64_option_TLB_Entry ST.tlb.

Lemma sv39_flush_va_filter_entry (tlb : TlbState) e asid va :
  e ∈ sfence_vma_filter (Some va) asid tlb <->
  negb ((match asid with
        | None => true
        | Some a => bool_decide (tlb_asid e = a) && negb (pte_G (tlb_pte e))
        end) && tlb_entry_matches_va e (tlb_asid e) va)%bool = true /\ e ∈ tlb.
Proof.
  unfold sfence_vma_filter, tlb_entry_matches_va. rewrite elem_of_filter, Is_true_true.
  assert (Hown : bool_decide (tlb_asid e = tlb_asid e) = true) by now apply bool_decide_eq_true.
  rewrite Hown, orb_true_r, andb_true_l.
  destruct asid as [a |]; [rewrite (andb_comm (negb (pte_G (tlb_pte e))) (bool_decide (tlb_asid e = a))) |]; reflexivity.
Qed.

Lemma sv39_flush_va_retains_witness (tlb : TlbState) e sent asid va :
  sv39_va_canonical va = true ->
  e ∈ tlb ->
  R_sv39_tlb_entry e sent ->
  (forall a, asid = Some a -> tlb_asid e = a ->
    tlb_entry_matches_va e (tlb_asid e) va = true ->
    ST.TLB_Entry_global sent = true -> pte_G (tlb_pte e) = true) ->
  Sail.flush_TLB_Entry sent asid None (Some va) ST.S_Stage = false ->
  e ∈ sfence_vma_filter (Some va) asid tlb.
Proof.
  intros Hcanon Hin Hentry Hcompatible Hkeep.
  rewrite (sail_sv39_flush_va_matches e sent asid va Hentry Hcanon) in Hkeep.
  apply sv39_flush_va_filter_entry. split; [|exact Hin].
  destruct (tlb_entry_matches_va e (tlb_asid e) va) eqn:Htag; [|now rewrite andb_false_r].
  destruct asid as [a |]; [|discriminate].
  destruct (decide (tlb_asid e = a)) as [Heq | Hneq].
  - assert (Hsame : bool_decide (tlb_asid e = a) = true) by now apply bool_decide_eq_true.
    rewrite Hsame, andb_true_l, andb_true_r in Hkeep.
    apply negb_false_iff in Hkeep.
    now rewrite Hsame, (Hcompatible a eq_refl Heq eq_refl Hkeep).
  - assert (Hdiff : bool_decide (tlb_asid e = a) = false) by now apply bool_decide_eq_false.
    now rewrite Hdiff.
Qed.

(** The compatibility condition applies when both the selected VA tag
    and the selected ASID match a surviving cache witness. *)
Theorem sv39_flush_va_preserves_tlb asid va tlb s :
  sv39_va_canonical va = true ->
  R_sv39_tlb_well_formed tlb s ->
  (forall slot e sent a,
    0 <= slot < 64 ->
    vec_access_dec (ST.register_lookup flush_va_reg s) slot = Some sent ->
    e ∈ tlb -> R_sv39_tlb_hit_entry e sent ->
    asid = Some a -> tlb_asid e = a ->
    tlb_entry_matches_va e (tlb_asid e) va = true ->
    ST.TLB_Entry_global sent = true -> pte_G (tlb_pte e) = true) ->
  R_sv39_tlb_well_formed (sfence_vma_filter (Some va) asid tlb)
    (sail_sv39_flush_regs asid (Some va) s).
Proof.
  intros Hcanon [Hrel Hwf] Hcompatible. split.
  - intros slot sent Hbounds Hslot Hstage.
    destruct (sail_sv39_flush_survivor asid (Some va) s slot sent Hbounds Hslot) as [Hbefore Hkeep].
    destruct (Hrel slot sent Hbounds Hbefore Hstage) as [e [Hin Hentry]].
    exists e. split; [|exact Hentry].
    eapply sv39_flush_va_retains_witness;
      [exact Hcanon | exact Hin | exact (sv39_tlb_hit_lookup _ _ Hentry) | |exact Hkeep].
    intros a Hasid Hsame Htag Hsail. eapply Hcompatible; eassumption.
  - intros slot sent Hbounds Hslot Hstage.
    destruct (sail_sv39_flush_survivor asid (Some va) s slot sent Hbounds Hslot) as [Hbefore _].
    exact (Hwf slot sent Hbounds Hbefore Hstage).
Qed.

Corollary sail_sv39_flush_va_all_asids_agrees base size va tlb s ram :
  sv39_va_canonical va = true ->
  R_sv39_tlb_well_formed tlb s ->
  exists tr,
    sail_run (registers_and_pte_reads base size) (Sail.flush_TLB None None (Some va) ST.S_Stage)
      (s, ram) tt (sail_sv39_flush_regs None (Some va) s, ram) tr /\
    ptw_read_txns base size tr = [] /\
    R_sv39_tlb_well_formed (sfence_vma_filter (Some va) None tlb)
      (sail_sv39_flush_regs None (Some va) s).
Proof.
  intros Hcanon Hwf.
  destruct (sail_sv39_flush_run base size None (Some va) s ram) as [tr [Hrun Htrace]].
  exists tr. split; [exact Hrun |]. split; [exact Htrace |].
  apply sv39_flush_va_preserves_tlb; [exact Hcanon | exact Hwf |].
  intros slot e sent a Hbounds Hslot Hin Hentry Habsurd. discriminate Habsurd.
Qed.

(** A targeted flush can leave an inherited-global slot without any
    RocqVM witness. The same Sail tag fixes the address match for every
    possible witness, including overlapping entries in the abstract set. *)
Theorem sv39_flush_va_inherited_global_breaks_relation (tlb : TlbState) s slot e sent a va :
  sv39_va_canonical va = true ->
  0 <= slot < 64 ->
  vec_access_dec (ST.register_lookup flush_va_reg s) slot = Some sent ->
  e ∈ tlb ->
  R_sv39_tlb_hit_entry e sent ->
  tlb_asid e = a ->
  tlb_entry_matches_va e (tlb_asid e) va = true ->
  ST.TLB_Entry_global sent = true ->
  pte_G (tlb_pte e) = false ->
  ~ R_sv39_tlb (sfence_vma_filter (Some va) (Some a) tlb)
      (sail_sv39_flush_regs (Some a) (Some va) s).
Proof.
  intros Hcanon Hbounds Hslot Hin Hentry Hasid Htag Hglobal Hlocal Hrel.
  pose proof (sv39_tlb_hit_lookup _ _ Hentry) as Hlookup.
  assert (Hafter :
    vec_access_dec (ST.register_lookup flush_va_reg (sail_sv39_flush_regs (Some a) (Some va) s))
      slot = Some sent).
  { rewrite sail_sv39_flush_slots by exact Hbounds.
    change (sail_sv39_tlb_keep (Some a) (Some va)
      (vec_access_dec (ST.register_lookup flush_va_reg s) slot) = Some sent).
    rewrite Hslot. unfold sail_sv39_tlb_keep.
    now rewrite (sail_sv39_flush_va_matches e sent (Some a) va Hlookup Hcanon),
      Hglobal, andb_false_r. }
  destruct (Hrel slot sent Hbounds Hafter (sv39_tlb_stage _ _ Hlookup))
    as [other [Hother Hotherentry]].
  pose proof (sv39_tlb_hit_lookup _ _ Hotherentry) as Hotherlookup.
  assert (Hother_asid : tlb_asid other = a).
  { rewrite <- (sv39_tlb_asid _ _ Hotherlookup), (sv39_tlb_asid _ _ Hlookup). exact Hasid. }
  assert (Hother_local : pte_G (tlb_pte other) = false).
  { rewrite <- (sv39_tlb_hit_pte _ _ Hotherentry), (sv39_tlb_hit_pte _ _ Hentry). exact Hlocal. }
  assert (Hother_tag : tlb_entry_matches_va other (tlb_asid other) va = true).
  { pose proof (sail_sv39_flush_va_matches e sent None va Hlookup Hcanon) as Htag1.
    pose proof (sail_sv39_flush_va_matches other sent None va Hotherlookup Hcanon) as Htag2.
    cbn beta iota in Htag1, Htag2. rewrite andb_true_l in Htag1, Htag2.
    now rewrite <- Htag2, Htag1. }
  apply sv39_flush_va_filter_entry in Hother as [Hkeep _].
  rewrite bool_decide_eq_true_2, Hother_local, Hother_tag in Hkeep by exact Hother_asid.
  discriminate Hkeep.
Qed.

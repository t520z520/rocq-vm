(** * Simulating direct translations and instruction fetches with the relaxed TLB *)
From Stdlib Require Import List.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import DirectTlbInvariant.

Lemma direct_lookup_in_relaxed_cache exact_cache relaxed_cache asid va entry :
  exact_cache ⊆ relaxed_cache ->
  tlb_direct_lookup exact_cache asid va = Some entry ->
  entry ∈ relaxed_cache /\ tlb_entry_matches_va entry asid va = true.
Proof.
  intros Hsubset. unfold tlb_direct_lookup.
  destruct (tlb_direct_slot_entry exact_cache (tlb_va_slot va)) as [candidate|] eqn:Hslot;
    try discriminate.
  destruct (tlb_entry_matches_va candidate asid va) eqn:Hmatch; try discriminate.
  intros [= <-]. split; [|exact Hmatch].
  apply Hsubset. exact (proj1 (tlb_direct_slot_entry_sound _ _ _ Hslot)).
Qed.

Theorem direct_translation_in_relaxed_cache cfg cs exact_cache relaxed_cache priv access va txns result :
  exact_cache ⊆ relaxed_cache ->
  translate_addr_direct cfg cs exact_cache priv access va txns result ->
  match result with
  | TransOk pa exact_after => exists relaxed_after,
      translate_addr cfg cs relaxed_cache priv access va txns (TransOk pa relaxed_after) /\
      exact_after ⊆ relaxed_after
  | TransFault exc =>
      translate_addr cfg cs relaxed_cache priv access va txns (TransFault exc)
  end.
Proof.
  intros Hsubset Hdirect. destruct Hdirect.
  - exists relaxed_cache. split; [now apply Trans_Bare|exact Hsubset].
  - now apply Trans_NonCanonical.
  - destruct (direct_lookup_in_relaxed_cache _ _ _ _ _ Hsubset H1) as [Hin Hmatch].
    exists relaxed_cache. split; [eapply Trans_TlbHitOk; eassumption|exact Hsubset].
  - destruct (direct_lookup_in_relaxed_cache _ _ _ _ _ Hsubset H1) as [Hin Hmatch].
    eapply Trans_TlbHitFault; eassumption.
  - eexists. split; [eapply Trans_PtwOk; eassumption|].
    unfold tlb_direct_fill. intros e He. apply elem_of_union in He as [He|He];
      apply elem_of_union.
    + now left.
    + right. apply Hsubset. now apply elem_of_filter in He as [_ He].
  - eapply Trans_PtwFault; eassumption.
Qed.

Theorem direct_fetch_half_in_relaxed_cache cfg cs exact_cache relaxed_cache ic priv va txns result :
  exact_cache ⊆ relaxed_cache ->
  fetch_half_using translate_addr_direct cfg cs exact_cache ic priv va txns result ->
  match result with
  | HalfOk h16 exact_after ic' => exists relaxed_after,
      fetch_half_using translate_addr cfg cs relaxed_cache ic priv va txns
        (HalfOk h16 relaxed_after ic') /\ exact_after ⊆ relaxed_after
  | HalfFault exc fva exact_after => exists relaxed_after,
      fetch_half_using translate_addr cfg cs relaxed_cache ic priv va txns
        (HalfFault exc fva relaxed_after) /\ exact_after ⊆ relaxed_after
  end.
Proof.
  intros Hsubset Hfetch. destruct Hfetch.
  1: { exists relaxed_cache. split; [apply FetchHalf_TransFault|exact Hsubset].
       exact (direct_translation_in_relaxed_cache _ _ _ _ _ _ _ _ _ Hsubset H). }
  all: match goal with
       | Hdirect : translate_addr_direct _ _ _ _ _ _ _ (TransOk _ _) |- _ =>
           destruct (direct_translation_in_relaxed_cache _ _ _ _ _ _ _ _ _ Hsubset Hdirect)
             as (relaxed_after & Hrelaxed & Hafter)
       end;
       exists relaxed_after; split; [econstructor; eassumption|exact Hafter].
Qed.

Theorem direct_fetch_in_relaxed_cache cfg h relaxed_cache txns result :
  hart_tlb h ⊆ relaxed_cache ->
  fetch_instr_using translate_addr_direct cfg h txns result ->
  match result with
  | FetchOk len raw insn exact_after ic => exists relaxed_after,
      fetch_instr_using translate_addr cfg (set_tlb h relaxed_cache) txns
        (FetchOk len raw insn relaxed_after ic) /\ exact_after ⊆ relaxed_after
  | FetchFault exc va exact_after => exists relaxed_after,
      fetch_instr_using translate_addr cfg (set_tlb h relaxed_cache) txns
        (FetchFault exc va relaxed_after) /\ exact_after ⊆ relaxed_after
  end.
Proof.
  intros Hsubset Hfetch. destruct Hfetch.
  - exists relaxed_cache. split; [now apply Fetch_Misaligned|exact Hsubset].
  - destruct (direct_fetch_half_in_relaxed_cache _ _ _ _ _ _ _ _ _ Hsubset H0)
      as (relaxed_after & Hhalf & Hafter).
    exists relaxed_after. split; [now apply Fetch_LoFault|exact Hafter].
  - destruct (direct_fetch_half_in_relaxed_cache _ _ _ _ _ _ _ _ _ Hsubset H0)
      as (relaxed_after & Hhalf & Hafter).
    exists relaxed_after. split; [now eapply Fetch_Compressed|exact Hafter].
  - destruct (direct_fetch_half_in_relaxed_cache _ _ _ _ _ _ _ _ _ Hsubset H0)
      as (relaxed_mid & Hlo & Hmid).
    destruct (direct_fetch_half_in_relaxed_cache _ _ _ _ _ _ _ _ _ Hmid H2)
      as (relaxed_after & Hhi & Hafter).
    exists relaxed_after. split; [eapply Fetch_HiFault; eassumption|exact Hafter].
  - destruct (direct_fetch_half_in_relaxed_cache _ _ _ _ _ _ _ _ _ Hsubset H0)
      as (relaxed_mid & Hlo & Hmid).
    destruct (direct_fetch_half_in_relaxed_cache _ _ _ _ _ _ _ _ _ Hmid H2)
      as (relaxed_after & Hhi & Hafter).
    exists relaxed_after. split; [eapply Fetch_32Ok; eassumption|exact Hafter].
Qed.

(** * Exact correspondence between sequential slot maps and direct TLB sets

    The proof relates the
    proof-only sequential `translate_addr_slots` machine to the executable
    direct-map relation, carrying equality of occupied slots to set members
    through successful fills and leaving both states unchanged on faults. *)
From Stdlib Require Import List ZArith Bool Lia.
From stdpp Require Import gmap sets bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import TlbBoundaryPolicy DirectTlbInvariant Sv39EquivTlbFill.

Open Scope Z_scope.

(** Slotwise equality, with the index constrained to be the entry's own
    low-six-VPN slot.  The bounds clause rules out unrepresented set entries. *)
Definition slot_set_exact (slots : Sv39SlotTable) (tlb : TlbState) : Prop :=
  (forall i e, 0 <= i < 64 ->
    (slots i = Some e <-> e ∈ tlb /\ tlb_entry_slot e = i)) /\
  (forall e, e ∈ tlb -> 0 <= tlb_entry_slot e < 64).

Lemma slot_set_exact_empty : slot_set_exact (fun _ => None) (∅ : TlbState).
Proof.
  split; [intros i e Hi; split; [discriminate | set_solver] | set_solver].
Qed.

Lemma slot_set_exact_unique slots tlb :
  slot_set_exact slots tlb -> tlb_slot_unique tlb.
Proof.
  intros [Hexact Hbound] e1 e2 Hin1 Hin2 Hslot.
  pose proof (Hbound e1 Hin1) as Hb1.
  pose proof (Hbound e2 Hin2) as Hb2.
  pose proof (proj2 (Hexact (tlb_entry_slot e1) e1 Hb1)
    (conj Hin1 eq_refl)) as Hslot1.
  pose proof (proj2 (Hexact (tlb_entry_slot e2) e2 Hb2)
    (conj Hin2 eq_refl)) as Hslot2.
  rewrite <- Hslot in Hslot2. congruence.
Qed.

Lemma slot_set_exact_direct_lookup slots tlb asid va :
  slot_set_exact slots tlb ->
  sv39_slot_choose slots asid va =
    tlb_direct_lookup tlb asid va.
Proof.
  intros Hexact. unfold sv39_slot_choose, tlb_direct_lookup.
  pose proof (tlb_va_slot_sail_hash va) as Hhash.
  (* `sv39_slot_index` is the same low-six-bit VPN index as `tlb_va_slot`. *)
  assert (Hindex : sv39_slot_index va = tlb_va_slot va).
  { unfold sv39_slot_index. symmetry. exact Hhash. }
  rewrite Hindex.
  destruct (tlb_direct_slot_entry tlb (tlb_va_slot va)) as [e |] eqn:Hfind.
  - destruct (tlb_direct_slot_entry_sound _ _ _ Hfind) as [Hin Hslot].
    destruct Hexact as [Hslot_exact Hbound].
    assert (Hslot_bound : 0 <= tlb_va_slot va < 64).
    { rewrite <- Hslot. now apply Hbound. }
    specialize (Hslot_exact (tlb_va_slot va) e Hslot_bound).
    assert (Hslots : slots (tlb_va_slot va) = Some e).
    { apply Hslot_exact. split; assumption. }
    rewrite Hslots.
    reflexivity.
  - destruct Hexact as [Hslot_exact Hbound].
    destruct (slots (tlb_va_slot va)) as [e |] eqn:Hslot; [|reflexivity].
    assert (Hslot_bound : 0 <= tlb_va_slot va < 64).
    { rewrite <- Hindex. unfold sv39_slot_index. apply sv39_tlb_hash_bounds. }
    apply (proj1 (Hslot_exact _ _ Hslot_bound)) in Hslot.
    destruct Hslot as [Hin Hentryslot].
    assert (Hfound : tlb_direct_slot_entry tlb (tlb_va_slot va) = Some e).
    { apply tlb_direct_slot_entry_complete; [exact Hin | exact Hentryslot |].
      eapply slot_set_exact_unique with slots; split; eassumption. }
    congruence.
Qed.

Lemma slot_set_exact_direct_fill slots tlb i e :
  slot_set_exact slots tlb ->
  0 <= i < 64 -> i = tlb_entry_slot e ->
  slot_set_exact (sv39_slot_write slots i e) (tlb_direct_fill tlb e).
Proof.
  intros [Hexact Hbound] Hi Heq. split.
  - intros j x Hj. unfold sv39_slot_write, tlb_direct_fill. cbn.
    destruct (decide (j = i)) as [Hji | Hji].
    + subst j. rewrite ?decide_True by reflexivity. split.
      * intro Hleft. inversion Hleft; subst x.
        split; [apply elem_of_union_l, elem_of_singleton; reflexivity | symmetry; exact Heq].
      * intros [Hin Hslot]. apply elem_of_union in Hin as [Hin | Hin].
        -- apply elem_of_singleton in Hin. subst x. rewrite ?decide_True by reflexivity.
           reflexivity.
        -- apply elem_of_filter in Hin as [Hkeep Hin].
           apply Is_true_eq_true, Bool.negb_true_iff, Z.eqb_neq in Hkeep. congruence.
    + rewrite ?decide_False by exact Hji. split.
      * intro Hleft. apply (proj1 (Hexact j x Hj)) in Hleft as [Hin Hslot].
        split; [|exact Hslot]. apply elem_of_union_r, elem_of_filter.
        split; [|exact Hin].
        assert (Hdiff : tlb_entry_slot x <> tlb_entry_slot e).
        { intro Heqslot. apply Hji. rewrite <- Hslot, Heq. exact Heqslot. }
        apply Z.eqb_neq in Hdiff. rewrite Hdiff. exact I.
      * intros [Hin Hslot]. apply elem_of_union in Hin as [Hin | Hin].
        -- apply elem_of_singleton in Hin. subst x. congruence.
        -- apply elem_of_filter in Hin as [Hkeep Hin].
           apply (proj2 (Hexact j x Hj)). split; [exact Hin | exact Hslot].
  - intros x Hx. unfold tlb_direct_fill in Hx. cbn in Hx.
    apply elem_of_union in Hx as [Hx | Hx].
    + apply elem_of_singleton in Hx. subst x. lia.
    + apply elem_of_filter in Hx as [_ Hin].
      specialize (Hbound x Hin). lia.
Qed.

Section DirectTranslationBridge.
  Context (cfg : PlatformConfig) (cs : CsrState) (priv : PrivilegeMode)
    (acc : AccessType) (va : vaddr).

  Theorem translate_addr_slots_direct_exact slots tlb txns result slots' :
    slot_set_exact slots tlb ->
    @translate_addr_slots cfg cs priv acc va slots txns result slots' ->
    exists tlb',
      slot_set_exact slots' tlb' /\
      translate_addr_direct cfg cs tlb priv acc va txns
        (match result with
         | inl pa => TransOk pa tlb'
         | inr exc => TransFault exc
         end).
  Proof.
    intros Hexact Hstep.
    destruct Hstep as
      [Hactive
      | Hactive Hcanon
      | e Hactive Hcanon Hchoose Hperm
      | e Hactive Hcanon Hchoose Hperm
      | txns lvl pte Hactive Hcanon Hmiss Hwalk
      | txns exc Hactive Hcanon Hmiss Hwalk].
    - exists tlb. split; [exact Hexact |]. now apply TransDirect_Bare.
    - exists tlb. split; [exact Hexact |]. now apply TransDirect_NonCanonical.
    - exists tlb. split; [exact Hexact |].
      rewrite (slot_set_exact_direct_lookup _ _ _ _ Hexact) in Hchoose.
      eapply TransDirect_TlbHitOk; eassumption.
    - exists tlb. split; [exact Hexact |].
      rewrite (slot_set_exact_direct_lookup _ _ _ _ Hexact) in Hchoose.
      eapply TransDirect_TlbHitFault; eassumption.
    - set (i := sv39_slot_index va).
      assert (Hi : 0 <= i < 64) by (unfold i, sv39_slot_index; apply sv39_tlb_hash_bounds).
      assert (Hentry_slot : tlb_entry_slot e = i).
      { unfold e, i, sv39_slot_index, tlb_entry_slot.
        apply tlb_slot_index_sail_hash. }
      assert (Hlookup_none : tlb_direct_lookup tlb (satp_asid (csr_satp cs)) va = None).
      { rewrite <- (slot_set_exact_direct_lookup _ _ _ _ Hexact). exact Hmiss. }
      exists (tlb_direct_fill tlb e). split.
      + eapply slot_set_exact_direct_fill; eauto.
      + eapply TransDirect_PtwOk; [eassumption | eassumption | exact Hlookup_none | exact Hwalk].
    - exists tlb. split; [exact Hexact |].
      assert (Hlookup_none : tlb_direct_lookup tlb (satp_asid (csr_satp cs)) va = None).
      { rewrite <- (slot_set_exact_direct_lookup _ _ _ _ Hexact). exact Hmiss. }
      eapply TransDirect_PtwFault; [eassumption | eassumption | exact Hlookup_none | exact Hwalk].
  Qed.
End DirectTranslationBridge.

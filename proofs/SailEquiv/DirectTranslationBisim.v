(** * Exact direct-TLB slot translation and invalidation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap sets bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import TlbBoundaryPolicy DirectTlbInvariant
  DirectSlotsCompatibility Sv39EquivTlbFill.

Open Scope Z_scope.

Lemma slot_set_exact_sfence slots tlb va asid :
  slot_set_exact slots tlb ->
  slot_set_exact (sv39_slot_flush va asid slots) (sfence_vma_filter va asid tlb).
Proof.
  intros [Hexact Hbounds]. split.
  - intros i e Hi. unfold sv39_slot_flush. split.
    + destruct (slots i) as [old |] eqn:Hold; [|discriminate].
      destruct (decide (old ∈ sfence_vma_filter va asid ({[old]} : TlbState)))
        as [Hlocal | Hlocal]; [|discriminate].
      intro H. injection H as <-.
      apply (Hexact i old Hi) in Hold as [Hmem Hidx]. split; [|exact Hidx].
      unfold sfence_vma_filter in *. apply elem_of_filter in Hlocal as [Hkeep _].
      apply elem_of_filter. now split.
    + intros [Hmem Hidx].
      assert (Hkeep : e ∈ sfence_vma_filter va asid ({[e]} : TlbState)).
      { unfold sfence_vma_filter in *. apply elem_of_filter in Hmem as [Hkeep _].
        apply elem_of_filter. split; [exact Hkeep | apply elem_of_singleton; reflexivity]. }
      pose proof (tlb_sfence_is_subset _ _ _ _ Hmem) as Hin.
      assert (Hslot : slots i = Some e) by (apply (Hexact i e Hi); now split).
      rewrite Hslot. now rewrite decide_True.
  - intros e Hin. apply Hbounds. now apply tlb_sfence_is_subset in Hin.
Qed.

Theorem translate_addr_direct_slots_exact cfg cs priv access va slots tlb txns result :
  slot_set_exact slots tlb ->
  translate_addr_direct cfg cs tlb priv access va txns result ->
  exists slots',
    match result with
    | TransOk pa tlb' =>
        slot_set_exact slots' tlb' /\
        translate_addr_slots cfg cs priv access va slots txns (inl pa) slots'
    | TransFault exc =>
        slots' = slots /\ translate_addr_slots cfg cs priv access va slots txns (inr exc) slots'
    end.
Proof.
  intros Hexact Hdirect.
  pose proof (slot_set_exact_direct_lookup slots tlb (satp_asid (csr_satp cs)) va Hexact) as Hlookup.
  destruct Hdirect.
  - exists slots. split; [exact Hexact | now apply SlotsBare].
  - exists slots. split; [reflexivity | now apply SlotsNonCanonical].
  - exists slots. split; [exact Hexact |].
    eapply SlotsHit; [eassumption | eassumption | rewrite Hlookup; eassumption | eassumption].
  - exists slots. split; [reflexivity |].
    eapply SlotsHitFault; [eassumption | eassumption | rewrite Hlookup; eassumption | eassumption].
  - exists (sv39_slot_write slots (sv39_slot_index va) entry). split.
    + eapply slot_set_exact_direct_fill; [exact Hexact | |].
      * unfold sv39_slot_index. apply sv39_tlb_hash_bounds.
      * unfold sv39_slot_index, entry, tlb_entry_slot. symmetry. apply tlb_slot_index_sail_hash.
    + eapply SlotsWalk; [eassumption | eassumption | rewrite Hlookup; eassumption | eassumption].
  - exists slots. split; [reflexivity |].
    eapply SlotsWalkFault; [eassumption | eassumption | rewrite Hlookup; eassumption | eassumption].
Qed.

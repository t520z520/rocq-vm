From Stdlib Require Import List ZArith Bool Lia.
From stdpp Require Import list gmap sets bitvector.definitions.
From SailStdpp Require Import Operators_mwords MachineWord Values.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailWordOps.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Open Scope Z_scope.

Definition tlb_slot_unique (tlb : TlbState) : Prop :=
  forall e1 e2, e1 ∈ tlb -> e2 ∈ tlb ->
    tlb_entry_slot e1 = tlb_entry_slot e2 -> e1 = e2.

Local Lemma direct_list_element {A} (x : A) (xs : list A) :
  List.In x xs <-> x ∈ xs.
Proof.
  induction xs as [|head tail IH].
  - rewrite elem_of_nil. reflexivity.
  - cbn [List.In]. rewrite elem_of_cons, <- IH. intuition congruence.
Qed.

Lemma tlb_direct_slot_entry_sound tlb slot e :
  tlb_direct_slot_entry tlb slot = Some e ->
  e ∈ tlb /\ tlb_entry_slot e = slot.
Proof.
  unfold tlb_direct_slot_entry. intro Hfind.
  apply find_some in Hfind as [Hin Hslot].
  split.
  - apply elem_of_elements. now apply direct_list_element.
  - apply Z.eqb_eq. exact Hslot.
Qed.

Lemma tlb_direct_slot_entry_complete tlb slot e :
  e ∈ tlb -> tlb_entry_slot e = slot ->
  tlb_slot_unique tlb ->
  tlb_direct_slot_entry tlb slot = Some e.
Proof.
  intros Hin Hslot Hunique. unfold tlb_direct_slot_entry.
  destruct (find (fun x => Z.eqb (tlb_entry_slot x) slot) (elements tlb))
    as [found |] eqn:Hfind; [|].
  - apply find_some in Hfind as [Hfound Hfoundslot].
    apply direct_list_element, elem_of_elements in Hfound.
    apply Z.eqb_eq in Hfoundslot.
    assert (found = e) by (eapply Hunique; eauto; congruence).
    now subst found.
  - exfalso.
    assert (In e (elements tlb)) as Hel by (now apply direct_list_element, elem_of_elements).
    pose proof (@List.find_none _ _ _ Hfind e Hel) as Hmissing.
    apply Z.eqb_neq in Hmissing. congruence.
Qed.

Lemma tlb_direct_slot_entry_unique tlb slot e1 e2 :
  tlb_slot_unique tlb ->
  tlb_direct_slot_entry tlb slot = Some e1 ->
  tlb_direct_slot_entry tlb slot = Some e2 -> e1 = e2.
Proof.
  intros Hunique H1 H2.
  destruct (tlb_direct_slot_entry_sound _ _ _ H1) as [Hin1 Hslot1].
  destruct (tlb_direct_slot_entry_sound _ _ _ H2) as [Hin2 Hslot2].
  eapply Hunique; eauto; congruence.
Qed.

Lemma tlb_slot_unique_direct_fill tlb e :
  tlb_slot_unique tlb -> tlb_slot_unique (tlb_direct_fill tlb e).
Proof.
  intros Hunique e1 e2 Hin1 Hin2 Hslots.
  unfold tlb_direct_fill in Hin1, Hin2.
  apply elem_of_union in Hin1 as [Hin1 | Hin1];
    apply elem_of_union in Hin2 as [Hin2 | Hin2].
  - apply elem_of_singleton in Hin1. apply elem_of_singleton in Hin2.
    congruence.
  - apply elem_of_singleton in Hin1. subst e1.
    apply elem_of_filter in Hin2 as [Hkeep Hin2].
    apply Is_true_eq_true in Hkeep. apply Bool.negb_true_iff in Hkeep. apply Z.eqb_neq in Hkeep.
    congruence.
  - apply elem_of_singleton in Hin2. subst e2.
    apply elem_of_filter in Hin1 as [Hkeep Hin1].
    apply Is_true_eq_true in Hkeep. apply Bool.negb_true_iff in Hkeep. apply Z.eqb_neq in Hkeep.
    congruence.
  - apply elem_of_filter in Hin1 as [Hkeep1 Hin1].
    apply elem_of_filter in Hin2 as [Hkeep2 Hin2].
    eapply Hunique; eauto.
Qed.

Lemma tlb_direct_fill_preserves_other_slot tlb e old :
  old ∈ tlb -> tlb_entry_slot old <> tlb_entry_slot e ->
  old ∈ tlb_direct_fill tlb e.
Proof.
  intros Hin Hneq. unfold tlb_direct_fill.
  apply elem_of_union_r. apply elem_of_filter.
  split; [|exact Hin].
  apply Z.eqb_neq in Hneq. rewrite Hneq. exact I.
Qed.

Lemma tlb_direct_fill_contains_new tlb e : e ∈ tlb_direct_fill tlb e.
Proof. unfold tlb_direct_fill. apply elem_of_union_l, elem_of_singleton. reflexivity. Qed.

Lemma tlb_slot_unique_sfence va asid tlb :
  tlb_slot_unique tlb ->
  tlb_slot_unique (sfence_vma_filter va asid tlb).
Proof.
  intros Hunique e1 e2 Hin1 Hin2 Hslots.
  unfold sfence_vma_filter in Hin1, Hin2.
  apply elem_of_filter in Hin1 as [_ Hin1].
  apply elem_of_filter in Hin2 as [_ Hin2].
  eapply Hunique; eauto.
Qed.

Lemma tlb_sfence_is_subset va asid tlb e :
  e ∈ sfence_vma_filter va asid tlb -> e ∈ tlb.
Proof. unfold sfence_vma_filter. intro Hin. now apply elem_of_filter in Hin as [_ Hin]. Qed.

Lemma uint_bv_unsigned_any n (w : mword n) :
  @Operators_mwords.uint n w = bv_unsigned w.
Proof.
  unfold Operators_mwords.uint, MachineWord.MachineWord.word_to_N.
  cbn. apply Z2N.id, bv_unsigned_in_range.
Qed.

Local Lemma sail_xor_zero (x : bv 6) :
  @xor_vec 6 x (Z_to_bv 6 0) = x.
Proof.
  change (bv_xor x (Z_to_bv 6 0) = x).
  apply bv_eq.
  pose proof (eq_refl : bv_unsigned (Z_to_bv 6 0) = 0) as Hzero.
  now rewrite bv_xor_unsigned, Hzero, Z.lxor_0_r.
Qed.

(** Sail's S-stage hash is the low six bits of the VPN.  The intermediate
    slice identity is supplied by [SailWordOps.sail_low6]; S-stage contributes
    a zero tag, so XOR leaves that slice unchanged. *)
Lemma tlb_slot_index_sail_hash (vpn : bv 27) :
  tlb_slot_index vpn = Sail.tlb_hash 39 vpn ST.S_Stage.
Proof.
  unfold tlb_slot_index, Sail.tlb_hash.
  change (bv_unsigned (bv_extract 0 6 vpn) =
    Operators_mwords.uint
      (@xor_vec 6 (@subrange_vec_dec 27 vpn 5 0) (Sail.zero_extend' 6 ('b"00")))).
  rewrite sail_low6.
  assert (Hzero : @Sail.zero_extend' 2 6 ('b"00") = Z_to_bv 6 0).
  { apply bv_eq. vm_compute. reflexivity. }
  rewrite Hzero, sail_xor_zero, uint_bv_unsigned_any.
  reflexivity.
Qed.

Lemma tlb_va_slot_sail_hash (va : vaddr) :
  tlb_va_slot va = Sail.tlb_hash 39 (va_vpn va) ST.S_Stage.
Proof. unfold tlb_va_slot. apply tlb_slot_index_sail_hash. Qed.

(** * Direct-map TLB correspondence after a generated Sail fill *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun Sv39EquivTlbHit Sv39EquivPtw
  Sv39EquivTlbFill Sv39EquivWalkBody Sv39EquivTlbInvariant Sv39EquivTranslateHit DirectTlbInvariant.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Import Sv39EquivPtw.
Open Scope Z_scope.

(** A Sail slot witness carries the occupied source slot as well as the
    abstract entry.  The slot clause is what lets a direct fill discard a
    colliding old source entry without losing the witness for another slot. *)
Definition R_sv39_direct_tlb_slots (tlb : TlbState) (s : ST.regstate) : Prop :=
  forall slot sent,
    0 <= slot < 64 ->
    vec_access_dec (ST.register_lookup
      (ST.R_vector_64_option_TLB_Entry ST.tlb) s) slot = Some sent ->
    ST.TLB_Entry_stage sent = ST.S_Stage ->
    exists e, e ∈ tlb /\ R_sv39_tlb_hit_entry e sent /\ tlb_entry_slot e = slot.

(** Reverse coverage is needed to turn a source direct-map hit into a Sail
    vector hit.  It intentionally has no injectivity clause: the fill proof
    only needs every retained source entry to remain represented at its slot. *)
Definition R_sv39_direct_tlb_sources (tlb : TlbState) (s : ST.regstate) : Prop :=
  forall e, e ∈ tlb ->
    exists sent,
      vec_access_dec (ST.register_lookup
        (ST.R_vector_64_option_TLB_Entry ST.tlb) s) (tlb_entry_slot e) = Some sent /\
      R_sv39_tlb_hit_entry e sent.

Theorem scalar_direct_tlb_walk_fill_preserves_slots_and_validity
    s tlb asid vmid (va : vaddr) pte pte_addr lvl global :
  R_sv39_direct_tlb_slots tlb s ->
  R_sv39_tlb_well_formed tlb s ->
  pte_is_valid_shape pte = true ->
  pte_is_leaf pte = true ->
  (pte_G pte = true -> global = true) ->
  R_sv39_direct_tlb_slots (tlb_direct_fill tlb
      (BuildTlbEntry asid (va_vpn va) lvl pte global))
    (sail_sv39_tlb_fill_regs s asid vmid (va_vpn va)
      (sail_sv39_leaf_ppn (sv39_level_nat lvl) va pte)
      pte pte_addr ST.PBMT_PMA (Z.of_nat (sv39_level_nat lvl)) global) /\
  R_sv39_tlb_well_formed (tlb_direct_fill tlb
      (BuildTlbEntry asid (va_vpn va) lvl pte global))
    (sail_sv39_tlb_fill_regs s asid vmid (va_vpn va)
      (sail_sv39_leaf_ppn (sv39_level_nat lvl) va pte)
      pte pte_addr ST.PBMT_PMA (Z.of_nat (sv39_level_nat lvl)) global).
Proof.
  intros Hslots Hwf Hshape Hleaf Hglobal.
  set (e := BuildTlbEntry asid (va_vpn va) lvl pte global).
  set (ppn := sail_sv39_leaf_ppn (sv39_level_nat lvl) va pte).
  set (vpn := va_vpn va).
  set (filled := sail_sv39_tlb_fill_regs s asid vmid vpn ppn pte pte_addr
    ST.PBMT_PMA (Z.of_nat (sv39_level_nat lvl)) global).
  assert (Hnew : R_sv39_tlb_hit_entry e
      (sail_sv39_tlb_fill_entry asid vmid vpn ppn pte pte_addr ST.PBMT_PMA
        (Z.of_nat (sv39_level_nat lvl)) global)).
  { subst e ppn vpn. apply sail_sv39_filled_walk_hit_entry. }
  assert (Hslot_new : tlb_entry_slot e = Sail.tlb_hash 39 vpn ST.S_Stage).
  { subst e vpn. unfold tlb_entry_slot, tlb_slot_index. apply tlb_slot_index_sail_hash. }
  pose proof (R_sv39_tlb_well_formed_walk_fill s tlb asid vmid
    va pte pte_addr lvl global Hwf Hshape Hleaf Hglobal)
    as Hrelaxed_wf.
  assert (Hdirect_slots : R_sv39_direct_tlb_slots (tlb_direct_fill tlb e) filled).
  { intros slot sent Hbound Hread Hstage.
    pose proof (sail_sv39_tlb_fill_slots s asid vmid vpn ppn pte pte_addr
      ST.PBMT_PMA (Z.of_nat (sv39_level_nat lvl)) global slot Hbound) as Hfill.
    unfold Sv39EquivTlbFill.sail_tlb_reg in Hfill.
    unfold filled in Hread. rewrite Hfill in Hread.
    destruct (Z.eq_dec slot (Sail.tlb_hash 39 vpn ST.S_Stage)) as [Heq | Hneq].
    - injection Hread as <-.
      exists e. split.
      + unfold tlb_direct_fill. apply elem_of_union_l, elem_of_singleton. reflexivity.
      + split; [exact Hnew|]. rewrite Hslot_new. symmetry. exact Heq.
    - destruct (Hslots slot sent Hbound Hread Hstage) as (old & Hold & Hrel & Holdslot).
      exists old. split.
      + unfold tlb_direct_fill. apply elem_of_union_r, elem_of_filter. split.
        * destruct (negb (Z.eqb (tlb_entry_slot old) (tlb_entry_slot e)))
            eqn:Hkeep; cbn; [exact I|].
          apply negb_false_iff in Hkeep. apply Z.eqb_eq in Hkeep.
          rewrite Holdslot, Hslot_new in Hkeep. congruence.
        * exact Hold.
      + split; [exact Hrel|exact Holdslot]. }
  split; [exact Hdirect_slots|].
  destruct Hrelaxed_wf as [_ Hvalid].
  split.
  - intros slot sent Hbound Hread Hstage.
    destruct (Hdirect_slots slot sent Hbound Hread Hstage) as (old & Hold & Hrel & _).
    now exists old.
  - exact Hvalid.
Qed.

(** Filling one Sail slot and evicting that source slot preserves reverse
    coverage for every source entry left by [tlb_direct_fill]. *)
Theorem scalar_direct_tlb_walk_fill_preserves_source_entries
    s tlb asid vmid (va : vaddr) pte pte_addr lvl global :
  R_sv39_direct_tlb_sources tlb s ->
  pte_is_valid_shape pte = true ->
  pte_is_leaf pte = true ->
  (pte_G pte = true -> global = true) ->
  R_sv39_direct_tlb_sources
    (tlb_direct_fill tlb (BuildTlbEntry asid (va_vpn va) lvl pte global))
    (sail_sv39_tlb_fill_regs s asid vmid (va_vpn va)
      (sail_sv39_leaf_ppn (sv39_level_nat lvl) va pte)
      pte pte_addr ST.PBMT_PMA (Z.of_nat (sv39_level_nat lvl)) global).
Proof.
  intros Hsources Hshape Hleaf Hglobal.
  set (e := BuildTlbEntry asid (va_vpn va) lvl pte global).
  set (vpn := va_vpn va).
  set (ppn := sail_sv39_leaf_ppn (sv39_level_nat lvl) va pte).
  set (filled := sail_sv39_tlb_fill_regs s asid vmid vpn ppn pte pte_addr
    ST.PBMT_PMA (Z.of_nat (sv39_level_nat lvl)) global).
  assert (Hnew : R_sv39_tlb_hit_entry e
      (sail_sv39_tlb_fill_entry asid vmid vpn ppn pte pte_addr ST.PBMT_PMA
        (Z.of_nat (sv39_level_nat lvl)) global)).
  { subst e vpn ppn. apply sail_sv39_filled_walk_hit_entry. }
  assert (Hslot_new : tlb_entry_slot e = Sail.tlb_hash 39 vpn ST.S_Stage).
  { subst e vpn. unfold tlb_entry_slot, tlb_slot_index. apply tlb_slot_index_sail_hash. }
  intros x Hx. unfold tlb_direct_fill in Hx.
  apply elem_of_union in Hx as [Hnewmem | Hretained].
  - apply elem_of_singleton in Hnewmem. subst x.
    exists (sail_sv39_tlb_fill_entry asid vmid vpn ppn pte pte_addr ST.PBMT_PMA
      (Z.of_nat (sv39_level_nat lvl)) global).
    split.
    + rewrite Hslot_new. unfold filled.
      rewrite sail_sv39_tlb_fill_slots by apply sv39_tlb_hash_bounds.
      destruct (Z.eq_dec (Sail.tlb_hash 39 vpn ST.S_Stage)
        (Sail.tlb_hash 39 vpn ST.S_Stage)); [reflexivity|contradiction].
    + exact Hnew.
  - apply elem_of_filter in Hretained as [Hkeep Hxold].
    apply Is_true_eq_true in Hkeep. apply negb_true_iff in Hkeep.
    apply Z.eqb_neq in Hkeep.
    destruct (Hsources x Hxold) as [sent [Hread Hrel]].
    assert (Hbound : 0 <= tlb_entry_slot x < 64).
    { unfold tlb_entry_slot. rewrite tlb_slot_index_sail_hash.
      apply sv39_tlb_hash_bounds. }
    exists sent. split.
    + unfold filled. rewrite sail_sv39_tlb_fill_slots by exact Hbound.
      destruct (Z.eq_dec (tlb_entry_slot x) (Sail.tlb_hash 39 vpn ST.S_Stage))
        as [Heq|Hneq].
      * exfalso. apply Hkeep. rewrite Hslot_new. exact Heq.
      * exact Hread.
    + exact Hrel.
Qed.

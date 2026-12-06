(** * Exact source and Sail slot selection for a direct-mapped Sv39 TLB *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  Sv39EquivTlbHit Sv39EquivTlbFill Sv39EquivTlbInvariant Sv39EquivPteRead Sv39EquivTranslateFault
  DirectTlbInvariant ScalarAccessDirectTlbFill Sv39EquivWalkRun.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

(** The source TLB represents only S-stage entries, so exact source/Sail
    selection also carries this small invariant for every occupied Sail slot. *)
Definition R_sv39_s_stage_pure (s : ST.regstate) : Prop :=
  forall slot sent, 0 <= slot < 64 ->
    vec_access_dec (ST.register_lookup
      (ST.R_vector_64_option_TLB_Entry ST.tlb) s) slot = Some sent ->
    ST.TLB_Entry_stage sent = ST.S_Stage.

Lemma scalar_sv39_tlb_reset_is_s_stage_pure s :
  R_sv39_s_stage_pure (sail_sv39_tlb_reset_regs s).
Proof.
  intros slot sent Hbound Hread.
  rewrite sail_sv39_tlb_reset_slots in Hread. discriminate.
Qed.

Lemma scalar_sv39_tlb_fill_preserves_s_stage_purity s asid vmid vpn ppn pte
    pte_addr pbmt level global :
  R_sv39_s_stage_pure s ->
  R_sv39_s_stage_pure
    (sail_sv39_tlb_fill_regs s asid vmid vpn ppn pte pte_addr pbmt level global).
Proof.
  intros Hpure slot sent Hbound Hread.
  pose proof (sail_sv39_tlb_fill_slots s asid vmid vpn ppn pte pte_addr pbmt
    level global slot Hbound) as Hfill.
  unfold Sv39EquivTlbFill.sail_tlb_reg in Hfill.
  rewrite Hfill in Hread.
  destruct (Z.eq_dec slot (Sail.tlb_hash 39 vpn ST.S_Stage)) as [Heq|Hneq].
  - injection Hread as <-. reflexivity.
  - eapply Hpure; [exact Hbound|exact Hread].
Qed.

Local Lemma scalar_sail_source_tlb_match e sent asid (va : vaddr) :
  R_sv39_tlb_hit_entry e sent ->
  Sail.match_TLB_Entry sent asid (Sail.zeros' 14)
    (@Sail.sign_extend' 27 47 (va_vpn va)) ST.S_Stage =
  tlb_entry_matches_va e asid va.
Proof.
  intro Hrel.
  eapply sail_sv39_tlb_match_agrees.
  - exact (sv39_tlb_hit_lookup _ _ Hrel).
  - left. exact (sv39_tlb_hit_global _ _ Hrel).
Qed.

(** Forward slot witnesses plus reverse source-entry coverage make direct
    misses and Sail's actual S-stage match decision equivalent. Uniqueness
    gives the source's [find] operation the same slot meaning as direct map. *)
Theorem scalar_direct_tlb_miss_iff_sail_miss tlb s asid (va : vaddr) :
  R_sv39_direct_tlb_slots tlb s ->
  R_sv39_direct_tlb_sources tlb s ->
  tlb_slot_unique tlb ->
  R_sv39_s_stage_pure s ->
  (tlb_direct_lookup tlb asid va = None <->
    s_stage_tlb_misses s asid (Sail.zeros' 14) (va_vpn va)).
Proof.
  intros Hforward Hreverse Hunique Hpure.
  unfold tlb_direct_lookup.
  set (slot := tlb_va_slot va).
  assert (Hslot_bound : 0 <= slot < 64).
  { unfold slot, tlb_va_slot. rewrite tlb_slot_index_sail_hash.
    apply sv39_tlb_hash_bounds. }
  assert (Hslot_hash : slot = Sail.tlb_hash 39 (va_vpn va) ST.S_Stage).
  { unfold slot, tlb_va_slot. apply tlb_va_slot_sail_hash. }
  destruct (tlb_direct_slot_entry tlb slot) as [e|] eqn:Hfind.
  - destruct (tlb_direct_slot_entry_sound _ _ _ Hfind) as [Hin Hentryslot].
    rewrite <- Hentryslot in Hslot_hash.
    destruct (Hreverse e Hin) as [sent [Hsail_slot Hentry]].
    assert (Hmatch : Sail.match_TLB_Entry sent asid (Sail.zeros' 14)
        (@Sail.sign_extend' 27 47 (va_vpn va)) ST.S_Stage =
        tlb_entry_matches_va e asid va).
    { exact (scalar_sail_source_tlb_match e sent asid va Hentry). }
    unfold s_stage_tlb_misses.
    rewrite <- Hslot_hash, Hsail_slot.
    rewrite Hmatch.
    destruct (tlb_entry_matches_va e asid va); cbn.
    + split; [discriminate |]. intro H; discriminate.
    + split; [intros _; reflexivity | intros _; reflexivity].
  - split.
    + intro Hnone. destruct (vec_access_dec
        (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
        (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage)) as [sent|] eqn:Hsail.
      * rewrite <- Hslot_hash in Hsail.
        pose proof (Hpure _ _ Hslot_bound Hsail) as Hstage.
        destruct (Hforward _ _ Hslot_bound Hsail Hstage) as [old [Hold [_ Holdslot]]].
        assert (Hcomplete := tlb_direct_slot_entry_complete tlb slot old Hold Holdslot Hunique).
        congruence.
      * unfold s_stage_tlb_misses. rewrite Hsail. exact I.
    + intro Hmiss. destruct (vec_access_dec
        (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
        (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage)) as [sent|] eqn:Hsail.
      * rewrite <- Hslot_hash in Hsail.
        pose proof (Hpure _ _ Hslot_bound Hsail) as Hstage.
        destruct (Hforward _ _ Hslot_bound Hsail Hstage) as [old [Hold [Hentry Holdslot]]].
        assert (Hcomplete := tlb_direct_slot_entry_complete tlb slot old Hold Holdslot Hunique).
        rewrite Hcomplete in Hfind. discriminate.
      * reflexivity.
Qed.

(** A direct source hit produces the exact generated lookup result and no bus
    traffic. This is the hit-side run consumed by the matched data/fetch path. *)
Theorem scalar_direct_tlb_hit_sail_lookup base size s ram tlb asid
    (va : vaddr) e :
  R_sv39_direct_tlb_sources tlb s ->
  tlb_direct_lookup tlb asid va = Some e ->
  exists sent tr,
    R_sv39_tlb_hit_entry e sent /\
    sail_run (registers_and_pte_reads base size)
      (Sail.lookup_TLB 39 asid (Sail.zeros' 14) (va_vpn va) ST.S_Stage)
      (s, ram) (Some (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage, sent))
      (s, ram) tr /\ ptw_read_txns base size tr = [].
Proof.
  intros Hreverse Hdirect.
  unfold tlb_direct_lookup in Hdirect.
  destruct (tlb_direct_slot_entry tlb (tlb_va_slot va)) as [found|] eqn:Hfind;
    [|discriminate].
  destruct (tlb_direct_slot_entry_sound _ _ _ Hfind) as [Hfound Hfoundslot].
  destruct (tlb_entry_matches_va found asid va) eqn:Hmatch;
    [|discriminate].
  injection Hdirect as Hfound_eq.
  subst found.
  destruct (Hreverse e Hfound) as [sent [Hslot Hentry]].
  assert (Hhash : tlb_entry_slot e = Sail.tlb_hash 39 (va_vpn va) ST.S_Stage).
  { rewrite Hfoundslot. unfold tlb_va_slot. apply tlb_va_slot_sail_hash. }
  rewrite Hhash in Hslot.
  destruct (sail_sv39_tlb_lookup_agrees base size s ram e sent asid
    (Sail.zeros' 14) va (va_vpn va) (sv39_tlb_hit_lookup _ _ Hentry)
    (or_introl (sv39_tlb_hit_global _ _ Hentry)) Hslot eq_refl Hmatch)
    as [tr [Hrun Htrace]].
  exists sent, tr. split; [exact Hentry|]. split; assumption.
Qed.

(** A source direct miss gives an actual generated [lookup_TLB] miss run. *)
Theorem scalar_direct_tlb_miss_sail_lookup base size s ram tlb asid
    (va : vaddr) :
  R_sv39_direct_tlb_slots tlb s ->
  R_sv39_direct_tlb_sources tlb s ->
  tlb_slot_unique tlb ->
  R_sv39_s_stage_pure s ->
  tlb_direct_lookup tlb asid va = None ->
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.lookup_TLB 39 asid (Sail.zeros' 14) (va_vpn va) ST.S_Stage)
      (s, ram) None (s, ram) tr /\ ptw_read_txns base size tr = [].
Proof.
  intros Hforward Hreverse Hunique Hpure Hmiss.
  assert (Hsailmiss : s_stage_tlb_misses s asid (Sail.zeros' 14) (va_vpn va)).
  { apply (proj1 (scalar_direct_tlb_miss_iff_sail_miss tlb s asid va
      Hforward Hreverse Hunique Hpure)). exact Hmiss. }
  exact (s_stage_tlb_misses_run base size s ram asid (Sail.zeros' 14)
    (va_vpn va) Hsailmiss).
Qed.

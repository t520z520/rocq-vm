From Stdlib Require Import List ZArith Bool.
From stdpp Require Import gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  Sv39EquivTlbFill Sv39EquivTlbHit Sv39EquivTlbMiss Sv39EquivTranslateFault
  Sv39EquivPteRead Sv39EquivPtw Sv39EquivWalkRun Sv39EquivWalkBody
  Sv39EquivTlbFlush Sv39EquivTlbFlushVa Sv39EquivTlbFlushTag.

Import Sv39EquivPtw Sv39EquivWalkRun.
Open Scope Z_scope.

(** A direct-mapped S-stage boundary policy. The table is kept as a function
    so it can be compared slot by slot with Sail's 64-entry vector. The set
    projection is the nondeterministic RocqVM TLB view used by [translate_addr]. *)
Definition Sv39SlotTable := Z -> option TlbEntry.

Definition sv39_slot_index (va : vaddr) : Z :=
  Sail.tlb_hash 39 (va_vpn va) ST.S_Stage.

Definition sv39_slot_choose (slots : Sv39SlotTable) (asid : asid_t)
    (va : vaddr) : option TlbEntry :=
  match slots (sv39_slot_index va) with
  | Some e => if tlb_entry_matches_va e asid va then Some e else None
  | None => None
  end.

Definition sv39_slot_write (slots : Sv39SlotTable) (i : Z) (e : TlbEntry)
    : Sv39SlotTable :=
  fun j => if decide (j = i) then Some e else slots j.

Definition sv39_tlb_register : ST.register :=
  ST.R_vector_64_option_TLB_Entry ST.tlb.

(** Exact, slotwise correspondence for Target 1. This compares occupancy at
    every hardware index and relates every occupied entry, so it excludes
    additional retained set entries from being mistaken for exact equality. *)
Definition sv39_exact_slots_related (slots : Sv39SlotTable) (s : ST.regstate) : Prop :=
  forall i, 0 <= i < 64 ->
    match slots i, vec_access_dec (ST.register_lookup sv39_tlb_register s) i with
    | None, None => True
    | Some e, Some sent => R_sv39_tlb_hit_entry e sent
    | _, _ => False
    end.

(** Weaker one-way relation for Target 2: the set abstraction may retain
    entries which a direct-mapped table has overwritten. *)
Definition sv39_slot_set_refines (slots : Sv39SlotTable) (tlb : TlbState) : Prop :=
  forall i e, 0 <= i < 64 -> slots i = Some e -> e ∈ tlb.

Lemma sv39_slot_choose_sound slots asid va e :
  sv39_slot_choose slots asid va = Some e ->
  slots (sv39_slot_index va) = Some e /\
  tlb_entry_matches_va e asid va = true.
Proof.
  unfold sv39_slot_choose.
  destruct (slots (sv39_slot_index va)) as [candidate |] eqn:Hslot;
    [|discriminate].
  destruct (tlb_entry_matches_va candidate asid va) eqn:Hmatch;
    [|discriminate].
  intro H. inversion H; subst. auto.
Qed.

Lemma sv39_slot_choose_member slots tlb asid va e :
  sv39_slot_set_refines slots tlb ->
  sv39_slot_choose slots asid va = Some e ->
  e ∈ tlb.
Proof.
  intros Href Hchoose.
  destruct (sv39_slot_choose_sound _ _ _ _ Hchoose) as [Hslot _].
  eapply Href; [apply sv39_tlb_hash_bounds | exact Hslot].
Qed.

Lemma sv39_slot_set_refines_write slots tlb i e :
  sv39_slot_set_refines slots tlb ->
  sv39_slot_set_refines (sv39_slot_write slots i e) ({[e]} ∪ tlb).
Proof.
  intros Href j x Hj Hx. unfold sv39_slot_write in Hx.
  destruct (decide (j = i)).
  - inversion Hx; subst. set_solver.
  - apply elem_of_union_r. exact (Href j x Hj Hx).
Qed.

Lemma sv39_exact_slots_related_fill s slots i asid vmid vpn ppn pte pte_addr lvl global :
  sv39_exact_slots_related slots s ->
  i = Sail.tlb_hash 39 vpn ST.S_Stage ->
  ST.TLB_Entry_ppn (sail_sv39_tlb_fill_entry asid vmid vpn ppn pte pte_addr ST.PBMT_PMA
    (Z.of_nat (sv39_level_nat lvl)) global) =
  ST.TLB_Entry_ppn (sv39_tlb_entry_template lvl pte) ->
  sv39_exact_slots_related
    (sv39_slot_write slots i (BuildTlbEntry asid vpn lvl pte global))
    (sail_sv39_tlb_fill_regs s asid vmid vpn ppn pte pte_addr ST.PBMT_PMA
      (Z.of_nat (sv39_level_nat lvl)) global).
Proof.
  intros Hrelated Hindex Hppn j Hj.
  unfold sv39_slot_write.
  destruct (decide (j = i)) as [Heq | Hneq].
  - assert (Hfilled : vec_access_dec
      (ST.register_lookup sv39_tlb_register
        (sail_sv39_tlb_fill_regs s asid vmid vpn ppn pte pte_addr ST.PBMT_PMA
          (Z.of_nat (sv39_level_nat lvl)) global)) j =
      Some (sail_sv39_tlb_fill_entry asid vmid vpn ppn pte pte_addr ST.PBMT_PMA
        (Z.of_nat (sv39_level_nat lvl)) global)).
    { rewrite sail_sv39_tlb_fill_slots by exact Hj.
      destruct (Z.eq_dec j (Sail.tlb_hash 39 vpn ST.S_Stage)); [reflexivity | congruence]. }
    rewrite Hfilled.
    now apply sail_sv39_filled_hit_entry.
  - assert (Hold : vec_access_dec
      (ST.register_lookup sv39_tlb_register
        (sail_sv39_tlb_fill_regs s asid vmid vpn ppn pte pte_addr ST.PBMT_PMA
          (Z.of_nat (sv39_level_nat lvl)) global)) j =
      vec_access_dec (ST.register_lookup sv39_tlb_register s) j).
    { rewrite sail_sv39_tlb_fill_slots by exact Hj.
      destruct (Z.eq_dec j (Sail.tlb_hash 39 vpn ST.S_Stage)); [congruence | reflexivity]. }
    rewrite Hold. exact (Hrelated j Hj).
Qed.

Theorem sv39_exact_slots_lookup_miss s slots asid vmid va :
  sv39_exact_slots_related slots s ->
  sv39_slot_choose slots asid va = None ->
  s_stage_tlb_misses s asid vmid (va_vpn va).
Proof.
  intros Hrelated. unfold sv39_slot_choose.
  specialize (Hrelated (sv39_slot_index va) (sv39_tlb_hash_bounds (va_vpn va))).
  destruct (slots (sv39_slot_index va)) as [e |] eqn:Hvm;
    destruct (vec_access_dec (ST.register_lookup sv39_tlb_register s)
      (sv39_slot_index va)) as [sent |] eqn:Hsail; try contradiction.
  - destruct (tlb_entry_matches_va e asid va) eqn:Hmatch; [discriminate |].
    intros _. eapply sail_sv39_tlb_misses_agrees.
    + exact (sv39_tlb_hit_lookup _ _ Hrelated).
    + left. exact (sv39_tlb_hit_global _ _ Hrelated).
    + exact Hsail.
    + exact Hmatch.
  - intros _. now apply s_stage_tlb_misses_empty.
Qed.

Theorem sv39_exact_slots_lookup_hit base size s ram slots asid vmid va e :
  sv39_exact_slots_related slots s ->
  sv39_slot_choose slots asid va = Some e ->
  exists sent tr,
    R_sv39_tlb_hit_entry e sent /\
    sail_run (registers_and_pte_reads base size)
      (Sail.lookup_TLB 39 asid vmid (va_vpn va) ST.S_Stage)
      (s, ram) (Some (sv39_slot_index va, sent)) (s, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intros Hrelated Hchoose.
  specialize (Hrelated (sv39_slot_index va) (sv39_tlb_hash_bounds (va_vpn va))).
  destruct (sv39_slot_choose_sound _ _ _ _ Hchoose) as [Hvm Hmatch].
  rewrite Hvm in Hrelated.
  destruct (vec_access_dec (ST.register_lookup sv39_tlb_register s)
    (sv39_slot_index va)) as [sent |] eqn:Hsail; [|contradiction].
  destruct (sail_sv39_tlb_lookup_agrees base size s ram e sent asid vmid va
    (va_vpn va) (sv39_tlb_hit_lookup _ _ Hrelated)
    (or_introl (sv39_tlb_hit_global _ _ Hrelated)) Hsail eq_refl Hmatch)
    as (tr & Hrun & Htrace).
  exists sent, tr. split; [exact Hrelated | exact (conj Hrun Htrace)].
Qed.

Section SelectedTranslation.
  Context (cfg : PlatformConfig) (cs : CsrState)
    (slots : Sv39SlotTable) (priv : PrivilegeMode) (acc : AccessType)
    (va : vaddr) (tlb : TlbState).

  Let eff := effective_priv cs priv acc.
  Let asid := satp_asid (csr_satp cs).

  (** When the indexed slot matches, the deterministic hit is an existing
      [Trans_TlbHitOk] derivation over a set containing all occupied slots. *)
  Lemma sv39_slot_hit_ok e :
    sv39_slot_set_refines slots tlb ->
    translation_active cs eff = true ->
    sv39_va_canonical va = true ->
    sv39_slot_choose slots asid va = Some e ->
    pte_check_perm cs eff acc (tlb_pte e) = true ->
    translate_addr cfg cs tlb priv acc va []
      (TransOk (pte_compose_paddr (tlb_level e) (tlb_pte e) va) tlb).
  Proof.
    intros Href Hactive Hcanon Hchoose Hperm.
    pose proof (sv39_slot_choose_member slots tlb asid va e Href Hchoose) as Hin.
    pose proof (sv39_slot_choose_sound slots asid va e Hchoose) as [_ Hmatch].
    eapply Trans_TlbHitOk; eassumption.
  Qed.

  Lemma sv39_slot_hit_fault e :
    sv39_slot_set_refines slots tlb ->
    translation_active cs eff = true ->
    sv39_va_canonical va = true ->
    sv39_slot_choose slots asid va = Some e ->
    pte_check_perm cs eff acc (tlb_pte e) = false ->
    translate_addr cfg cs tlb priv acc va []
      (TransFault (page_fault_exc acc)).
  Proof.
    intros Href Hactive Hcanon Hchoose Hperm.
    pose proof (sv39_slot_choose_member slots tlb asid va e Href Hchoose) as Hin.
    pose proof (sv39_slot_choose_sound slots asid va e Hchoose) as [_ Hmatch].
    eapply Trans_TlbHitFault; eassumption.
  Qed.

  (** On a deterministic slot miss, the selected PTW transition is admitted
      by the existing nondeterministic relation, even if another set entry
      would also permit a hit. Sail's miss fill overwrites one slot; its
      projection is therefore a subset of the VM's set-union fill. *)
  Lemma sv39_slot_miss_ptw_ok txns lvl pte :
    sv39_slot_choose slots asid va = None ->
    translation_active cs eff = true ->
    sv39_va_canonical va = true ->
    sv39_ptw cfg cs eff acc va 2%nat (satp_ppn (csr_satp cs)) txns
      (Some (lvl, pte)) None ->
    translate_addr cfg cs tlb priv acc va txns
      (TransOk (pte_compose_paddr lvl pte va)
        ({[BuildTlbEntry asid (va_vpn va) lvl pte (ptw_trace_global txns)]} ∪ tlb)).
  Proof.
    intros _ Hactive Hcanon Hwalk.
    eapply Trans_PtwOk; eassumption.
  Qed.

  Lemma sv39_slot_miss_ptw_fault txns exc :
    sv39_slot_choose slots asid va = None ->
    translation_active cs eff = true ->
    sv39_va_canonical va = true ->
    sv39_ptw cfg cs eff acc va 2%nat (satp_ppn (csr_satp cs)) txns
      None (Some exc) ->
    translate_addr cfg cs tlb priv acc va txns (TransFault exc).
  Proof.
    intros _ Hactive Hcanon Hwalk.
    eapply Trans_PtwFault; eassumption.
  Qed.
End SelectedTranslation.

(* Two distinct 4 KiB pages that hash to the same S-stage slot. A fill
   of B drops the cached translation for A on the Sail side. Set union
   retains A and still admits the cached-translation rule. *)
Theorem sv39_colliding_slot_fill_leaves_extra_set_hit s pte_a pte_b pte_addr_a pte_addr_b :
  let va_a := Z_to_bv 64 0 in
  let va_b := Z_to_bv 64 0x40000 in
  let asid := Z_to_bv 16 0 in
  let vmid := Sail.zeros' 14 in
  let a := BuildTlbEntry asid (va_vpn va_a) Lvl4K pte_a false in
  let b := BuildTlbEntry asid (va_vpn va_b) Lvl4K pte_b false in
  let s_a := sail_sv39_tlb_fill_regs s asid vmid (va_vpn va_a)
    (sail_sv39_leaf_ppn 0 va_a pte_a) pte_a pte_addr_a ST.PBMT_PMA 0 false in
  let s_b := sail_sv39_tlb_fill_regs s_a asid vmid (va_vpn va_b)
    (sail_sv39_leaf_ppn 0 va_b pte_b) pte_b pte_addr_b ST.PBMT_PMA 0 false in
  a ∈ (({[b]} ∪ {[a]}) : TlbState) /\
  tlb_entry_matches_va a asid va_a = true /\
  s_stage_tlb_misses s_b asid vmid (va_vpn va_a).
Proof.
  intros va_a va_b asid vmid a b s_a s_b.
  split; [set_solver |]. split; [reflexivity |].
  assert (Hhash : sv39_slot_index va_a = sv39_slot_index va_b)
    by (vm_compute; reflexivity).
  eapply sail_sv39_tlb_misses_agrees with
    (e := b)
    (sent := sail_sv39_tlb_fill_entry asid vmid (va_vpn va_b)
      (sail_sv39_leaf_ppn 0 va_b pte_b) pte_b pte_addr_b ST.PBMT_PMA 0 false).
  - unfold b. apply sail_sv39_filled_lookup_entry.
  - left. reflexivity.
  - unfold s_b. change (vec_access_dec (ST.register_lookup sv39_tlb_register
      (sail_sv39_tlb_fill_regs s_a asid vmid (va_vpn va_b)
        (sail_sv39_leaf_ppn 0 va_b pte_b) pte_b pte_addr_b ST.PBMT_PMA 0 false))
      (sv39_slot_index va_a) =
      Some (sail_sv39_tlb_fill_entry asid vmid (va_vpn va_b)
        (sail_sv39_leaf_ppn 0 va_b pte_b) pte_b pte_addr_b ST.PBMT_PMA 0 false)).
    rewrite Hhash. unfold sv39_slot_index.
    rewrite sail_sv39_tlb_fill_slots by apply sv39_tlb_hash_bounds.
    destruct (Z.eq_dec _ _); [reflexivity | contradiction].
  - reflexivity.
Qed.

Section OrderedTranslation.
  Context (cfg : PlatformConfig) (cs : CsrState) (priv : PrivilegeMode)
    (acc : AccessType) (va : vaddr).

  Let eff := effective_priv cs priv acc.
  Let asid := satp_asid (csr_satp cs).

  (* A sequential S-stage step consults its indexed slot before choosing
     the hit or walk. It retains the page-table trace on a walk and updates
     just the selected slot on a successful fill. *)
  Inductive translate_addr_slots (slots : Sv39SlotTable) :
      list BusTxn -> (paddr + Exception)%type -> Sv39SlotTable -> Prop :=
  | SlotsBare :
      translation_active cs eff = false ->
      translate_addr_slots slots nil (inl va) slots
  | SlotsNonCanonical :
      translation_active cs eff = true ->
      sv39_va_canonical va = false ->
      translate_addr_slots slots nil (inr (page_fault_exc acc)) slots
  | SlotsHit e :
      translation_active cs eff = true ->
      sv39_va_canonical va = true ->
      sv39_slot_choose slots asid va = Some e ->
      pte_check_perm cs eff acc (tlb_pte e) = true ->
      translate_addr_slots slots nil
        (inl (pte_compose_paddr (tlb_level e) (tlb_pte e) va)) slots
  | SlotsHitFault e :
      translation_active cs eff = true ->
      sv39_va_canonical va = true ->
      sv39_slot_choose slots asid va = Some e ->
      pte_check_perm cs eff acc (tlb_pte e) = false ->
      translate_addr_slots slots nil (inr (page_fault_exc acc)) slots
  | SlotsWalk txns lvl pte :
      translation_active cs eff = true ->
      sv39_va_canonical va = true ->
      sv39_slot_choose slots asid va = None ->
      sv39_ptw cfg cs eff acc va 2%nat (satp_ppn (csr_satp cs)) txns
        (Some (lvl, pte)) None ->
      let e := BuildTlbEntry asid (va_vpn va) lvl pte (ptw_trace_global txns) in
      translate_addr_slots slots txns (inl (pte_compose_paddr lvl pte va))
        (sv39_slot_write slots (sv39_slot_index va) e)
  | SlotsWalkFault txns exc :
      translation_active cs eff = true ->
      sv39_va_canonical va = true ->
      sv39_slot_choose slots asid va = None ->
      sv39_ptw cfg cs eff acc va 2%nat (satp_ppn (csr_satp cs)) txns None (Some exc) ->
      translate_addr_slots slots txns (inr exc) slots.

  Theorem translate_addr_slots_refines_set slots tlb txns result slots' :
    sv39_slot_set_refines slots tlb ->
    translate_addr_slots slots txns result slots' ->
    exists tlb',
      sv39_slot_set_refines slots' tlb' /\
      translate_addr cfg cs tlb priv acc va txns
        (match result with inl pa => TransOk pa tlb' | inr exc => TransFault exc end).
  Proof.
    intros Href Hstep. destruct Hstep.
    - exists tlb. split; [exact Href | now apply Trans_Bare].
    - exists tlb. split; [exact Href | now apply Trans_NonCanonical].
    - exists tlb. split; [exact Href | eapply sv39_slot_hit_ok; eassumption].
    - exists tlb. split; [exact Href | eapply sv39_slot_hit_fault; eassumption].
    - exists ({[e]} ∪ tlb). split.
      + now apply sv39_slot_set_refines_write.
      + eapply Trans_PtwOk; eassumption.
    - exists tlb. split; [exact Href | eapply Trans_PtwFault; eassumption].
  Qed.
End OrderedTranslation.

Definition sv39_slot_flush (va : option vaddr) (asid : option asid_t)
    (slots : Sv39SlotTable) : Sv39SlotTable :=
  fun i =>
    match slots i with
    | None => None
    | Some e => if decide (e ∈ sfence_vma_filter va asid ({[e]} : TlbState))
                then Some e else None
    end.

Lemma sv39_slot_flush_refines_set va asid slots tlb :
  sv39_slot_set_refines slots tlb ->
  sv39_slot_set_refines (sv39_slot_flush va asid slots) (sfence_vma_filter va asid tlb).
Proof.
  intros Href i e Hi Hkeep. unfold sv39_slot_flush in Hkeep.
  destruct (slots i) as [old |] eqn:Hold; [|discriminate].
  destruct (decide (old ∈ sfence_vma_filter va asid ({[old]} : TlbState)))
    as [Hlocal |]; [|discriminate].
  injection Hkeep as <-.
  unfold sfence_vma_filter in Hlocal |- *.
  apply elem_of_filter in Hlocal as [Hfilter _].
  apply elem_of_filter. exact (conj Hfilter (Href i old Hi Hold)).
Qed.

Local Lemma sv39_slot_flush_entry_kept e sent va asid :
  R_sv39_tlb_hit_entry e sent ->
  (forall v, va = Some v -> sv39_va_canonical v = true) ->
  e ∈ sfence_vma_filter va asid ({[e]} : TlbState) <->
  Sail.flush_TLB_Entry sent asid None va ST.S_Stage = false.
Proof.
  intros Hentry Hcanonical.
  pose proof (sv39_tlb_hit_lookup _ _ Hentry) as Hlookup.
  pose proof (sv39_tlb_hit_global _ _ Hentry) as Hglobal.
  assert (Hin : e ∈ ({[e]} : TlbState)) by set_solver.
  destruct va as [va |].
  - rewrite sv39_flush_va_filter_entry, Bool.negb_true_iff,
      (sail_sv39_flush_va_matches e sent asid va Hlookup (Hcanonical va eq_refl)), Hglobal.
    tauto.
  - unfold Sail.flush_TLB_Entry.
    rewrite (sv39_tlb_stage _ _ Hlookup), (sv39_tlb_asid _ _ Hlookup), Hglobal.
    unfold sfence_vma_filter. rewrite elem_of_filter, Is_true_true, Bool.negb_true_iff.
    destruct asid as [a |].
    + assert (Htest : @eq_vec 16 (tlb_asid e) a = bool_decide (tlb_asid e = a)).
      { apply Bool.eq_true_iff_eq. now rewrite eq_vec_true_iff, bool_decide_eq_true. }
      rewrite Htest, (Bool.andb_comm (negb (tlb_global e)) (bool_decide (tlb_asid e = a))).
      tauto.
    + tauto.
Qed.

Theorem sv39_exact_slots_flush s slots va asid :
  sv39_exact_slots_related slots s ->
  (forall v, va = Some v -> sv39_va_canonical v = true) ->
  sv39_exact_slots_related (sv39_slot_flush va asid slots) (sail_sv39_flush_regs asid va s).
Proof.
  intros Hrel Hcanonical i Hi. specialize (Hrel i Hi).
  unfold sv39_tlb_register in *.
  rewrite sail_sv39_flush_slots by exact Hi.
  unfold sv39_slot_flush, sail_sv39_tlb_keep, Sv39EquivTlbFlush.flush_reg.
  destruct (slots i) as [e |] eqn:Hvm;
    destruct (vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
      i) as [sent |] eqn:Hsail; try contradiction; [|exact I].
  pose proof (sv39_slot_flush_entry_kept e sent va asid Hrel Hcanonical) as Hkeep.
  destruct (Sail.flush_TLB_Entry sent asid None va ST.S_Stage) eqn:Hflush.
  - destruct (decide (e ∈ sfence_vma_filter va asid ({[e]} : TlbState))) as [Hin |]; [|exact I].
    apply Hkeep in Hin. discriminate.
  - destruct (decide (e ∈ sfence_vma_filter va asid ({[e]} : TlbState))) as [|Hout]; [exact Hrel |].
    exfalso. apply Hout. now apply Hkeep.
Qed.

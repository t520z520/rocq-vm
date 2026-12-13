From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun Sv39EquivPteRead
  Sv39EquivWalkRun Sv39EquivWalkBody Sv39EquivPtw Sv39EquivTlbFill Sv39EquivTlbHit
  Sv39EquivTranslateFault Sv39EquivTranslateSuccess Sv39EquivTranslateHit.

Import ListNotations Sv39EquivWalkRun Sv39EquivPtw.
Open Scope Z_scope.

Local Definition tlb_reg : ST.register := ST.R_vector_64_option_TLB_Entry ST.tlb.

(** Each occupied S-stage slot denotes a valid leaf. Its global bit includes
    the leaf's G bit and can also include G inherited from a nonleaf. *)
Definition R_sv39_tlb_well_formed (tlb : TlbState) (s : ST.regstate) : Prop :=
  R_sv39_tlb tlb s /\
  forall slot sent,
    0 <= slot < 64 ->
    vec_access_dec (ST.register_lookup tlb_reg s) slot = Some sent ->
    ST.TLB_Entry_stage sent = ST.S_Stage ->
    pte_is_valid_shape (ST.TLB_Entry_pte sent) = true /\
    pte_is_leaf (ST.TLB_Entry_pte sent) = true /\
    (pte_G (ST.TLB_Entry_pte sent) = true -> ST.TLB_Entry_global sent = true).

Definition sail_sv39_tlb_reset_regs (s : ST.regstate) : ST.regstate :=
  ST.register_set tlb_reg (vector_init 64 None) s.

Lemma sail_sv39_tlb_reset_slots s slot :
  vec_access_dec (ST.register_lookup tlb_reg (sail_sv39_tlb_reset_regs s)) slot = None.
Proof.
  unfold sail_sv39_tlb_reset_regs. rewrite ST.register_lookup_set.
  unfold vec_access_dec.
  change (access_list_dec (List.repeat (@None ST.TLB_Entry) 64%nat) slot = None).
  unfold access_list_dec, access_list_inc, length_list.
  destruct (_ <? 0); [reflexivity | apply nth_repeat].
Qed.

Theorem sail_sv39_tlb_reset_establishes base size s ram :
  exists tr,
    sail_run (registers_and_pte_reads base size) (Sail.reset_TLB tt)
      (s, ram) tt (sail_sv39_tlb_reset_regs s, ram) tr /\
    ptw_read_txns base size tr = [] /\
    R_sv39_tlb_well_formed (∅ : TlbState) (sail_sv39_tlb_reset_regs s).
Proof.
  eexists. split.
  - unfold Sail.reset_TLB, sail_sv39_tlb_reset_regs. econstructor; [reflexivity | constructor].
  - split; [reflexivity |]. split; unfold R_sv39_tlb;
      intros slot sent Hslot Hread Hstage; rewrite sail_sv39_tlb_reset_slots in Hread;
      discriminate.
Qed.

Lemma sv39_success_walk_leaf_facts cfg cs eff acc base size va s ram
    level table txns leaf_level leaf_pte :
  sv39_success_walk_reads cfg cs eff acc base size va s ram level table txns leaf_level leaf_pte ->
  (leaf_level <= level)%nat /\ pte_is_valid_shape leaf_pte = true /\
  pte_is_leaf leaf_pte = true /\
  (pte_G leaf_pte = true -> sv39_walk_has_global txns = true).
Proof.
  induction 1 as [level table pte Hread Hshape Hleaf Halign Hpermit
    |level table pte next leaf_level leaf_pte Hread Hshape Hleaf HA HD HU Htail
      [Hlevel [Hleafshape [Hleafkind Hglobal]]]].
  - split; [lia |]. split; [exact Hshape |]. split; [exact Hleaf |].
    intro HG. cbn [sv39_walk_has_global existsb]. now rewrite HG.
  - split; [lia |]. split; [exact Hleafshape |]. split; [exact Hleafkind |].
    intro HG.
    cbn [sv39_walk_has_global existsb]. unfold sv39_walk_has_global in Hglobal.
    now rewrite (Hglobal HG), orb_true_r.
Qed.

Theorem R_sv39_tlb_well_formed_walk_fill s tlb asid vmid va pte pte_addr lvl global :
  R_sv39_tlb_well_formed tlb s ->
  pte_is_valid_shape pte = true ->
  pte_is_leaf pte = true ->
  (pte_G pte = true -> global = true) ->
  R_sv39_tlb_well_formed ({[BuildTlbEntry asid (va_vpn va) lvl pte global]} ∪ tlb)
    (sail_sv39_tlb_fill_regs s asid vmid (va_vpn va)
      (sail_sv39_leaf_ppn (sv39_level_nat lvl) va pte) pte pte_addr ST.PBMT_PMA
      (Z.of_nat (sv39_level_nat lvl)) global).
Proof.
  intros [Hrel Hleaf] Hshape Hkind Hglobal. split.
  - now apply R_sv39_tlb_walk_fill.
  - intros slot sent Hslot Hread Hstage.
    unfold tlb_reg in Hread.
    rewrite sail_sv39_tlb_fill_slots in Hread by exact Hslot.
    destruct (Z.eq_dec slot (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage)).
    + injection Hread as <-.
      pose proof (sail_sv39_filled_walk_hit_entry asid vmid va pte pte_addr lvl global) as Hnew.
      pose proof (sv39_tlb_hit_pte _ _ Hnew) as Hpte.
      cbn [tlb_pte] in Hpte.
      rewrite Hpte. repeat split; assumption.
    + exact (Hleaf slot sent Hslot Hread Hstage).
Qed.

Local Lemma sv39_level_nat_roundtrip n :
  (n < 3)%nat -> sv39_level_nat (level_of_nat n) = n.
Proof. destruct n as [|[|[|n]]]; [reflexivity | reflexivity | reflexivity | lia]. Qed.

Theorem sv39_translate_canonical_success_preserves_tlb_on_miss cfg cs tlb vm_priv vm_access
    base size va s ram access priv txns leaf_level leaf_pte :
  let eff := effective_priv cs vm_priv vm_access in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  let asid := satp_asid (csr_satp cs) in
  let pa := pte_compose_paddr (level_of_nat leaf_level) leaf_pte va in
  R_sv39_tlb_well_formed tlb s ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv eff priv ->
  sv39_permission_access vm_access access ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
  s_stage_tlb_misses s (satp_asid (csr_satp cs)) (Sail.zeros' 14) (va_vpn va) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) s))
    (MachineWord.N_to_word 1 1) = true ->
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) =
    MachineWord.N_to_word 2 2 ->
  (priv = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  sv39_success_walk_reads cfg cs eff vm_access base size va s ram 2 table txns leaf_level leaf_pte ->
  translate_addr cfg cs tlb vm_priv vm_access va txns
    (TransOk pa ({[BuildTlbEntry asid (va_vpn va) (level_of_nat leaf_level) leaf_pte (ptw_trace_global txns)]} ∪ tlb)) /\
  exists tr pte_addr global,
    let s' := sail_sv39_tlb_fill_regs s asid (Sail.zeros' 14) (va_vpn va)
      (sail_sv39_leaf_ppn leaf_level va leaf_pte) leaf_pte pte_addr ST.PBMT_PMA
      (Z.of_nat leaf_level) global in
    sail_run (registers_and_pte_reads base size)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram)
      (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', ram) tr /\
    ptw_read_txns base size tr = txns /\
    global = sv39_walk_has_global txns /\
    R_sv39_tlb_well_formed ({[BuildTlbEntry asid (va_vpn va) (level_of_nat leaf_level) leaf_pte (ptw_trace_global txns)]} ∪ tlb) s'.
Proof.
  intros eff table asid pa Hwf Hactive Hcanon Hpriv Haccess Hsatp Hstatus Hmiss
    Hmisa Hsxl Huser Hsse Hpbmt Hreads.
  destruct (sv39_success_walk_leaf_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hreads)
    as [Hlevel [Hshape [Hleaf Hglobal_leaf]]].
  destruct (sv39_translate_canonical_success_global_agrees_on_miss cfg cs tlb vm_priv vm_access
    base size va s ram access priv txns leaf_level leaf_pte Hactive Hcanon Hpriv Haccess
    Hsatp Hstatus Hmiss Hmisa Hsxl Huser Hsse Hpbmt Hreads)
    as [Hvm [tr [pte_addr [global [Hrun [Htrace Hglobal]]]]]].
  split; [exact Hvm |]. exists tr, pte_addr, global.
  split; [exact Hrun |]. split; [exact Htrace |]. split; [exact Hglobal |].
  pose proof (R_sv39_tlb_well_formed_walk_fill s tlb asid (Sail.zeros' 14) va leaf_pte
    pte_addr (level_of_nat leaf_level) global Hwf Hshape Hleaf) as Hfilled.
  rewrite sv39_level_nat_roundtrip in Hfilled by lia.
  assert (Hg : pte_G leaf_pte = true -> global = true).
  { rewrite Hglobal. exact Hglobal_leaf. }
  change (global = ptw_trace_global txns) in Hglobal. rewrite <- Hglobal.
  exact (Hfilled Hg).
Qed.

Theorem sail_sv39_cached_entry_match_agrees e sent asid vmid va :
  R_sv39_tlb_hit_entry e sent ->
  Sail.match_TLB_Entry sent asid vmid (@Sail.sign_extend' 27 47 (va_vpn va)) ST.S_Stage =
  tlb_entry_matches_va e asid va.
Proof.
  intro Hentry. apply sail_sv39_tlb_match_agrees.
  - exact (sv39_tlb_hit_lookup _ _ Hentry).
  - left. exact (sv39_tlb_hit_global _ _ Hentry).
Qed.

Local Lemma sail_sv39_match_s_stage sent asid vmid (vpn : mword 27) :
  Sail.match_TLB_Entry sent asid vmid (@Sail.sign_extend' 27 47 vpn) ST.S_Stage = true ->
  ST.TLB_Entry_stage sent = ST.S_Stage.
Proof.
  unfold Sail.match_TLB_Entry. cbn beta iota zeta.
  intros H. apply andb_true_iff in H as [_ H]. apply andb_true_iff in H as [_ H].
  now apply bool_decide_eq_true in H.
Qed.

(** Classify the slot chosen by Sail's hash. Other RocqVM entries may
    match independently, since the RocqVM cache is a set. *)
Theorem sv39_tlb_well_formed_select tlb s asid vmid va :
  R_sv39_tlb_well_formed tlb s ->
  s_stage_tlb_misses s asid vmid (va_vpn va) \/
  exists e sent,
    e ∈ tlb /\ R_sv39_tlb_hit_entry e sent /\
    vec_access_dec (ST.register_lookup tlb_reg s)
      (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage) = Some sent /\
    pte_is_valid_shape (tlb_pte e) = true /\ pte_is_leaf (tlb_pte e) = true /\
    tlb_entry_matches_va e asid va = true.
Proof.
  intros [Hrel Hwf].
  pose proof (sv39_tlb_hash_bounds (va_vpn va)) as Hbounds.
  destruct (vec_access_dec (ST.register_lookup tlb_reg s)
    (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage)) as [sent |] eqn:Hslot.
  - destruct (Sail.match_TLB_Entry sent asid vmid (@Sail.sign_extend' 27 47 (va_vpn va))
      ST.S_Stage) eqn:Hmatch.
    + right. pose proof (sail_sv39_match_s_stage sent asid vmid (va_vpn va) Hmatch) as Hstage.
      destruct (Hrel _ _ Hbounds Hslot Hstage) as [e [Hin Hentry]].
      destruct (Hwf _ _ Hbounds Hslot Hstage) as [Hshape [Hleaf _]].
      pose proof (sail_sv39_cached_entry_match_agrees e sent asid vmid va Hentry) as Htest.
      rewrite (sv39_tlb_hit_pte _ _ Hentry) in Hshape, Hleaf.
      exists e, sent. split; [exact Hin |]. split; [exact Hentry |].
      split; [reflexivity |]. split; [exact Hshape |]. split; [exact Hleaf |].
      rewrite Htest in Hmatch. exact Hmatch.
    + left. unfold tlb_reg in Hslot. unfold s_stage_tlb_misses. now rewrite Hslot.
  - left. now apply s_stage_tlb_misses_empty.
Qed.

(** A successful canonical translation with no PTE reads must have used a
    permitted cached entry, since every successful walk reads a PTE. *)
Theorem sv39_translate_cached_success_iff cfg cs tlb priv access va pa :
  let eff := effective_priv cs priv access in
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  (translate_addr cfg cs tlb priv access va [] (TransOk pa tlb) <->
   exists e, e ∈ tlb /\
     tlb_entry_matches_va e (satp_asid (csr_satp cs)) va = true /\
     pte_check_perm cs eff access (tlb_pte e) = true /\
     pa = pte_compose_paddr (tlb_level e) (tlb_pte e) va).
Proof.
  intros eff Hactive Hcanon. subst eff. split.
  - intro Htrans. inversion Htrans; subst; cbv zeta in *; try congruence.
    + change (translation_active cs (effective_priv cs priv access) = false) in H0.
      congruence.
    + match goal with Hin : ?entry ∈ tlb |- _ =>
        exists entry; split; [exact Hin |]; split; [eassumption |]; split; [eassumption | reflexivity]
      end.
    + match goal with Hwalk : sv39_ptw _ _ _ _ _ _ _ [] (Some _) None |- _ => inversion Hwalk end.
  - intros [e [Hin [Hmatch [Hperm ->]]]]. eapply Trans_TlbHitOk; eassumption.
Qed.

(** Both caches can reuse the filled entry under a different ASID when
    a nonleaf provided G and the leaf G bit is clear. *)
Theorem sail_sv39_lookup_inherited_global_fill base size s ram old_asid asid vmid
    va pte pte_addr lvl :
  let idx := Sail.tlb_hash 39 (va_vpn va) ST.S_Stage in
  let ppn := sail_sv39_leaf_ppn (sv39_level_nat lvl) va pte in
  let level := Z.of_nat (sv39_level_nat lvl) in
  let ent := sail_sv39_tlb_fill_entry old_asid vmid (va_vpn va) ppn pte pte_addr ST.PBMT_PMA level true in
  let filled := sail_sv39_tlb_fill_regs s old_asid vmid (va_vpn va) ppn pte pte_addr ST.PBMT_PMA level true in
  let e := BuildTlbEntry old_asid (va_vpn va) lvl pte true in
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.lookup_TLB 39 asid vmid (va_vpn va) ST.S_Stage)
      (filled, ram) (Some (idx, ent)) (filled, ram) tr /\
    ptw_read_txns base size tr = [] /\
    tlb_entry_matches_va e asid va = true.
Proof.
  intros idx ppn level ent filled e.
  assert (Hmatch : tlb_entry_matches_va e asid va = true).
  { unfold tlb_entry_matches_va, e. cbn [tlb_global tlb_level tlb_vpn].
    destruct lvl; cbn [orb andb]; apply bool_decide_eq_true_2; reflexivity. }
  assert (Hslot : vec_access_dec (ST.register_lookup tlb_reg filled) idx = Some ent).
  { unfold filled, tlb_reg. rewrite sail_sv39_tlb_fill_slots by apply sv39_tlb_hash_bounds.
    unfold idx. destruct (Z.eq_dec _ _); [reflexivity | contradiction]. }
  destruct (sail_sv39_tlb_lookup_agrees base size filled ram e ent asid vmid va
    (va_vpn va) ltac:(apply sail_sv39_filled_lookup_entry) (or_introl eq_refl)
    Hslot eq_refl Hmatch) as [tr [Hlookup Htrace]].
  exists tr. split; [exact Hlookup | now split].
Qed.

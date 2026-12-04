From Stdlib Require Import List ZArith.
From stdpp Require Import gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun Sv39EquivPteRead
  Sv39EquivWalkRun Sv39EquivWalkBody Sv39EquivAddress Sv39EquivPtw Sv39EquivTlbHit
  Sv39EquivTlbHitBody Sv39EquivTlbFill Sv39EquivTranslateSuccess.

Import ListNotations Sv39EquivAddress Sv39EquivPtw Sv39EquivWalkRun.
Open Scope Z_scope.

(** The hit comparison uses the Sail slot actually selected by the VPN
    hash and the corresponding entry in the RocqVM TLB set. *)
Theorem sv39_translate_cached_success_agrees cfg cs tlb vm_priv vm_access
    base size va s ram access priv e sent :
  let eff := effective_priv cs vm_priv vm_access in
  let asid := satp_asid (csr_satp cs) in
  let pa := pte_compose_paddr (tlb_level e) (tlb_pte e) va in
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv eff priv ->
  sv39_permission_access vm_access access ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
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
  e ∈ tlb ->
  R_sv39_tlb_hit_entry e sent ->
  (ST.TLB_Entry_global sent = pte_G (tlb_pte e) \/ tlb_asid e = asid) ->
  vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
    (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage) = Some sent ->
  tlb_entry_matches_va e asid va = true ->
  pte_is_valid_shape (tlb_pte e) = true ->
  pte_is_leaf (tlb_pte e) = true ->
  pte_check_perm cs eff vm_access (tlb_pte e) = true ->
  translate_addr cfg cs tlb vm_priv vm_access va [] (TransOk pa tlb) /\
  exists tr, sail_run (registers_and_pte_reads base size)
    (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram)
    (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intros eff asid pa Hactive Hcanonical Hpriv Haccess Hsatp Hstatus Hmisa Hsxl Huser Hsse Hpbmte
    Hin Hentry Hglobal Hslot Hmatch Hshape Hleaf Hallow.
  pose proof (sail_sv39_tlb_hit_paddr_agrees e sent va Hentry) as Hpa.
  destruct Hentry as [Hentry Hpte _ Hpbmt].
  split.
  { eapply Trans_TlbHitOk; eassumption. }
  destruct (sail_sv39_tlb_lookup_agrees base size s ram e sent asid (Sail.zeros' 14) va
    (va_vpn va) Hentry Hglobal Hslot eq_refl Hmatch) as [t_lookup [Hlookup Hlookup_trace]].
  destruct (sail_sv39_tlb_hit_body_success base size s ram cs eff vm_access priv access
    asid (Sail.zeros' 14) (va_vpn va) (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage) sent
    (tlb_pte e) Hpriv Haccess Hsse Hpbmte Hpte Hshape Hleaf Hallow) as [t_hit [Hhit Hhit_trace]].
  pose proof (sail_translate_sv39_from_tlb_hit _ _ _ _
    (Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs))) _ _ _ _ _ _ _ _ _ _ _ _
    Hlookup Hhit) as Htranslate.
  destruct (sail_sv39_translateAddr_success_from_translate cs eff base size va s ram s access priv
    _ _ _ Hactive Hcanonical Hpriv Hsatp Hstatus Hmisa Hsxl Huser vm_access Haccess Htranslate)
    as [tr [Hrun Htrace]].
  unfold Sail.tlb_get_pbmt in Hrun. rewrite Hpa, Hpbmt in Hrun.
  exists tr. split; [exact Hrun |]. now rewrite Htrace, ptw_read_txns_app, Hlookup_trace, Hhit_trace.
Qed.

(** The abstract TLB may retain an entry evicted from the direct-mapped
    Sail TLB. Every occupied S-stage Sail slot has a RocqVM witness. *)
Definition R_sv39_tlb (tlb : TlbState) (s : ST.regstate) : Prop :=
  forall slot sent,
    0 <= slot < 64 ->
    vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
      slot = Some sent ->
    ST.TLB_Entry_stage sent = ST.S_Stage ->
    exists e, e ∈ tlb /\ R_sv39_tlb_hit_entry e sent.

Theorem R_sv39_tlb_fill s tlb e asid vmid vpn ppn pte pte_addr pbmt level global :
  R_sv39_tlb tlb s ->
  R_sv39_tlb_hit_entry e
    (sail_sv39_tlb_fill_entry asid vmid vpn ppn pte pte_addr pbmt level global) ->
  R_sv39_tlb ({[e]} ∪ tlb)
    (sail_sv39_tlb_fill_regs s asid vmid vpn ppn pte pte_addr pbmt level global).
Proof.
  intros Htlb Hnew slot sent Hslot Hread Hstage.
  pose proof (sail_sv39_tlb_fill_slots s asid vmid vpn ppn pte pte_addr pbmt level global slot Hslot)
    as Hfilled.
  change (vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb)
      (sail_sv39_tlb_fill_regs s asid vmid vpn ppn pte pte_addr pbmt level global)) slot =
    if Z.eq_dec slot (Sail.tlb_hash 39 vpn ST.S_Stage) then
      Some (sail_sv39_tlb_fill_entry asid vmid vpn ppn pte pte_addr pbmt level global)
    else vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s) slot)
    in Hfilled.
  rewrite Hfilled in Hread.
  destruct (Z.eq_dec slot (Sail.tlb_hash 39 vpn ST.S_Stage)).
  - injection Hread as <-. exists e. split; [set_solver | exact Hnew].
  - destruct (Htlb slot sent Hslot Hread Hstage) as [old [Hin Hrel]].
    exists old. split; [set_solver | exact Hrel].
Qed.

Corollary R_sv39_tlb_walk_fill s tlb asid vmid va pte pte_addr lvl global :
  R_sv39_tlb tlb s ->
  R_sv39_tlb ({[mkTlbEntry asid (va_vpn va) lvl pte]} ∪ tlb)
    (sail_sv39_tlb_fill_regs s asid vmid (va_vpn va)
      (sail_sv39_leaf_ppn (sv39_level_nat lvl) va pte) pte pte_addr ST.PBMT_PMA
      (Z.of_nat (sv39_level_nat lvl)) global).
Proof.
  intro Htlb. apply R_sv39_tlb_fill; [exact Htlb | apply sail_sv39_filled_walk_hit_entry].
Qed.

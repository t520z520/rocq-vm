From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  Sv39EquivPteRead Sv39EquivWalkRun Sv39EquivWalkBody Sv39EquivTranslateFault
  Sv39EquivPtw Sv39EquivTlbFill Sv39EquivTlbHit Sv39EquivTranslateHit Sv39EquivTlbHitFault Sv39EquivTlbInvariant.

Import ListNotations Sv39EquivWalkRun Sv39EquivPtw.
Open Scope Z_scope.

(** The executable lookup reads one register and tests the entry at the
    hash of the requested VPN. A hit certifies that slot and its tag. *)
Lemma sail_sv39_lookup_hit_inv base size s ram asid vmid va index sent final tr :
  sail_run (registers_and_pte_reads base size)
    (Sail.lookup_TLB 39 asid vmid (va_vpn va) ST.S_Stage)
    (s, ram) (Some (index, sent)) final tr ->
  index = Sail.tlb_hash 39 (va_vpn va) ST.S_Stage /\
  vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
    index = Some sent /\
  Sail.match_TLB_Entry sent asid vmid (@Sail.sign_extend' 27 47 (va_vpn va)) ST.S_Stage = true /\
  final = (s, ram) /\ ptw_read_txns base size tr = [].
Proof.
  intro Hrun.
  set (slot := Sail.tlb_hash 39 (va_vpn va) ST.S_Stage).
  set (entries := ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s).
  set (test := fun e => Sail.match_TLB_Entry e asid vmid
    (@Sail.sign_extend' 27 47 (va_vpn va)) ST.S_Stage).
  set (result := match vec_access_dec entries slot with
    | None => None
    | Some entry => if test entry then Some (slot, entry) else None
    end).
  assert (Hexact : exists tr', sail_run (registers_and_pte_reads base size)
      (Sail.lookup_TLB 39 asid vmid (va_vpn va) ST.S_Stage)
      (s, ram) result (s, ram) tr' /\ ptw_read_txns base size tr' = []).
  { unfold Sail.lookup_TLB. eexists. split.
    - eapply SailRunNext; [reflexivity | constructor].
    - reflexivity. }
  destruct Hexact as [tr' [Hrun' Htrace]].
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hrun') as [Hresult [-> ->]].
  unfold result in Hresult.
  destruct (vec_access_dec entries slot) as [entry |] eqn:Hslot; [|discriminate].
  destruct (test entry) eqn:Htest; [|discriminate].
  injection Hresult as -> ->.
  repeat split; assumption.
Qed.

(** The well-formed-state invariant supplies the set member corresponding
    to a selected slot. Agreement of effective G with leaf G, or equality
    of the ASIDs, ensures this witness also hits in RocqVM. *)
Lemma sv39_shared_lookup_hit_witness base size s ram tlb asid vmid va index sent final tr :
  R_sv39_tlb_well_formed tlb s ->
  sail_run (registers_and_pte_reads base size)
    (Sail.lookup_TLB 39 asid vmid (va_vpn va) ST.S_Stage)
    (s, ram) (Some (index, sent)) final tr ->
  (ST.TLB_Entry_global sent = pte_G (ST.TLB_Entry_pte sent) \/ ST.TLB_Entry_asid sent = asid) ->
  exists e, e ∈ tlb /\ R_sv39_tlb_hit_entry e sent /\
    tlb_entry_matches_va e asid va = true /\
    (ST.TLB_Entry_global sent = pte_G (tlb_pte e) \/ tlb_asid e = asid) /\
    vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
      (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage) = Some sent /\
    pte_is_valid_shape (tlb_pte e) = true /\ pte_is_leaf (tlb_pte e) = true.
Proof.
  intros Hwf Hrun Hcompat.
  destruct (sail_sv39_lookup_hit_inv _ _ _ _ _ _ _ _ _ _ _ Hrun)
    as [-> [Hslot [Hhit [_ _]]]].
  destruct (sv39_tlb_well_formed_select tlb s asid vmid va Hwf) as
    [Hmiss | [e [chosen [Hin [Hentry [Hchosen [Hshape [Hleaf _]]]]]]]].
  - unfold s_stage_tlb_misses in Hmiss. rewrite Hslot, Hhit in Hmiss. discriminate.
  - change (vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
      (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage) = Some chosen) in Hchosen.
    rewrite Hslot in Hchosen. injection Hchosen as Hsame. subst chosen.
    pose proof (sv39_tlb_hit_lookup _ _ Hentry) as Hlookup.
    rewrite (sv39_tlb_hit_pte _ _ Hentry), (sv39_tlb_asid _ _ Hlookup) in Hcompat.
    pose proof (sail_sv39_tlb_match_agrees e sent asid vmid va Hlookup Hcompat) as Hmatch.
    rewrite Hhit in Hmatch.
    exists e. split; [exact Hin |]. split; [exact Hentry |].
    split; [symmetry; exact Hmatch |]. split; [exact Hcompat |].
    split; [exact Hslot |]. now split.
Qed.

(** Once the two caches share the selected hit, the same permission test
    selects either a physical address or a page fault. Both cases leave
    the Sail registers and RAM intact and issue no PTE reads. *)
Theorem sv39_translate_shared_lookup_hit_agrees cfg cs tlb vm_priv vm_access
    base size va s ram access priv index sent lookup_final lookup_tr :
  let eff := effective_priv cs vm_priv vm_access in
  let asid := satp_asid (csr_satp cs) in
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
  R_sv39_tlb_well_formed tlb s ->
  sail_run (registers_and_pte_reads base size)
    (Sail.lookup_TLB 39 asid (Sail.zeros' 14) (va_vpn va) ST.S_Stage)
    (s, ram) (Some (index, sent)) lookup_final lookup_tr ->
  (ST.TLB_Entry_global sent = pte_G (ST.TLB_Entry_pte sent) \/ ST.TLB_Entry_asid sent = asid) ->
  exists e, e ∈ tlb /\ R_sv39_tlb_hit_entry e sent /\ tlb_entry_matches_va e asid va = true /\
    if pte_check_perm cs eff vm_access (tlb_pte e) then
      let pa := pte_compose_paddr (tlb_level e) (tlb_pte e) va in
      translate_addr cfg cs tlb vm_priv vm_access va [] (TransOk pa tlb) /\
      exists tr, sail_run (registers_and_pte_reads base size)
        (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram)
        (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s, ram) tr /\
        ptw_read_txns base size tr = []
    else
      translate_addr cfg cs tlb vm_priv vm_access va [] (TransFault (page_fault_exc vm_access)) /\
      exists tr context, sail_run (registers_and_pte_reads base size)
        (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram)
        (Values.Err (context, tt)) (s, ram) tr /\
        ptw_read_txns base size tr = [] /\
        Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
          Z_to_bv 6 (exception_code (page_fault_exc vm_access)) /\
        ST.ExceptionContext_excinfo context = va /\
        ST.ExceptionContext_excinfo_is_gva context = false.
Proof.
  intros eff asid Hactive Hcanonical Hpriv Haccess Hsatp Hstatus Hmisa Hsxl Huser
    Hsse Hpbmte Hwf Hlookup Hcompat.
  destruct (sv39_shared_lookup_hit_witness _ _ _ _ _ _ _ _ _ _ _ _ Hwf Hlookup Hcompat)
    as [e [Hin [Hentry [Hmatch [Hglobal [Hslot [Hshape Hleaf]]]]]]].
  exists e. split; [exact Hin |]. split; [exact Hentry |]. split; [exact Hmatch |].
  destruct (pte_check_perm cs eff vm_access (tlb_pte e)) eqn:Hperm.
  - exact (sv39_translate_cached_success_agrees cfg cs tlb vm_priv vm_access
      base size va s ram access priv e sent Hactive Hcanonical Hpriv Haccess Hsatp
      Hstatus Hmisa Hsxl Huser Hsse Hpbmte Hin Hentry Hglobal Hslot Hmatch Hshape Hleaf Hperm).
  - exact (sv39_translate_cached_fault_agrees cfg cs tlb vm_priv vm_access
      base size va s ram access priv e sent Hactive Hcanonical Hpriv Haccess Hsatp
      Hstatus Hmisa Hsxl Huser Hsse Hpbmte Hin Hentry Hglobal Hslot Hmatch Hshape Hleaf Hperm).
Qed.

Local Lemma sv39_success_walk_leaf_allowed cfg cs eff acc base size va s ram
    level table txns leaf_level leaf_pte :
  sv39_success_walk_reads cfg cs eff acc base size va s ram level table txns leaf_level leaf_pte ->
  pte_check_perm cs eff acc leaf_pte = true.
Proof. induction 1; assumption. Qed.

(** Repeat an allowed canonical query immediately after its miss fills the
    selected slot. RocqVM takes the walk and then the cached translation.
    Sail produces the same two addresses and the second query reads no PTE. *)
Theorem sv39_translate_miss_then_repeat_agrees cfg cs tlb vm_priv vm_access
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
  let new_tlb := {[mkTlbEntry asid (va_vpn va) (level_of_nat leaf_level) leaf_pte]} ∪ tlb in
  translate_addr cfg cs tlb vm_priv vm_access va txns (TransOk pa new_tlb) /\
  translate_addr cfg cs new_tlb vm_priv vm_access va [] (TransOk pa new_tlb) /\
  exists tr_miss tr_hit s',
    let query := Sail.translateAddr (ST.Virtaddr va) access priv in
    let response := Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt) in
    sail_run (registers_and_pte_reads base size) query
      (s, ram) response (s', ram) tr_miss /\
    sail_run (registers_and_pte_reads base size) query
      (s', ram) response (s', ram) tr_hit /\
    ptw_read_txns base size tr_miss = txns /\
    ptw_read_txns base size tr_hit = [] /\
    R_sv39_tlb_well_formed new_tlb s'.
Proof.
  intros eff table asid pa Hwf Hactive Hcanon Hpriv Haccess Hsatp Hstatus Hmiss
    Hmisa Hsxl Huser Hsse Hpbmt Hreads new_tlb.
  destruct (sv39_translate_canonical_success_preserves_tlb_on_miss
    cfg cs tlb vm_priv vm_access base size va s ram access priv txns leaf_level leaf_pte
    Hwf Hactive Hcanon Hpriv Haccess Hsatp Hstatus Hmiss Hmisa Hsxl Huser Hsse Hpbmt Hreads)
    as [Hvm_miss [tr_miss [pte_addr [global [Hrun_miss [Htrace_miss [_ Hwf']]]]]]].
  set (s' := sail_sv39_tlb_fill_regs s asid (Sail.zeros' 14) (va_vpn va)
    (sail_sv39_leaf_ppn leaf_level va leaf_pte) leaf_pte pte_addr ST.PBMT_PMA
    (Z.of_nat leaf_level) global) in Hrun_miss, Hwf'.
  set (ent := sail_sv39_tlb_fill_entry asid (Sail.zeros' 14) (va_vpn va)
    (sail_sv39_leaf_ppn leaf_level va leaf_pte) leaf_pte pte_addr ST.PBMT_PMA
    (Z.of_nat leaf_level) global).
  set (e := mkTlbEntry asid (va_vpn va) (level_of_nat leaf_level) leaf_pte).
  destruct (sv39_success_walk_leaf_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hreads)
    as [Hlevel [Hshape [Hleaf _]]].
  assert (Hentry : R_sv39_tlb_hit_entry e ent).
  { unfold ent, e.
    assert (Hnat : sv39_level_nat (level_of_nat leaf_level) = leaf_level).
    { destruct leaf_level as [|[|[|n]]]; [reflexivity | reflexivity | reflexivity | lia]. }
    pose proof (sail_sv39_filled_walk_hit_entry asid (Sail.zeros' 14) va leaf_pte
      pte_addr (level_of_nat leaf_level) global) as Hfilled.
    now rewrite Hnat in Hfilled. }
  assert (Hslot : vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s')
      (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage) = Some ent).
  { unfold s'. rewrite sail_sv39_tlb_fill_slots by apply sv39_tlb_hash_bounds.
    destruct (Z.eq_dec _ _); [reflexivity | contradiction]. }
  assert (Hmatch : tlb_entry_matches_va e asid va = true).
  { unfold tlb_entry_matches_va, e. cbn [tlb_asid tlb_pte tlb_level tlb_vpn].
    rewrite bool_decide_eq_true_2, Bool.orb_true_r, Bool.andb_true_l by reflexivity.
    destruct (level_of_nat leaf_level); now rewrite bool_decide_eq_true_2 by reflexivity. }
  assert (Hin : e ∈ new_tlb) by (unfold new_tlb, e; set_solver).
  assert (Hcompat : ST.TLB_Entry_global ent = pte_G (tlb_pte e) \/ tlb_asid e = asid)
    by (right; reflexivity).
  pose proof (sv39_success_walk_leaf_allowed _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hreads) as Hallowed.
  assert (Hframe : forall r,
      ST.register_beq r (ST.R_vector_64_option_TLB_Entry ST.tlb) = false ->
      ST.register_lookup r s' = ST.register_lookup r s).
  { intros r Hother. unfold s'. now apply sail_sv39_tlb_fill_other_register. }
  destruct (sv39_translate_cached_success_agrees cfg cs new_tlb vm_priv vm_access
    base size va s' ram access priv e ent Hactive Hcanon Hpriv Haccess
    ltac:(rewrite Hframe by reflexivity; exact Hsatp)
    ltac:(rewrite Hframe by reflexivity; exact Hstatus)
    ltac:(rewrite Hframe by reflexivity; exact Hmisa)
    ltac:(rewrite Hframe by reflexivity; exact Hsxl)
    ltac:(intros ->; rewrite Hframe by reflexivity; now apply Huser)
    ltac:(rewrite Hframe by reflexivity; exact Hsse)
    ltac:(rewrite Hframe by reflexivity; exact Hpbmt)
    Hin Hentry Hcompat Hslot Hmatch Hshape Hleaf Hallowed)
    as [Hvm_hit [tr_hit [Hrun_hit Htrace_hit]]].
  split; [exact Hvm_miss |]. split; [exact Hvm_hit |].
  exists tr_miss, tr_hit, s'. split; [exact Hrun_miss |]. split; [exact Hrun_hit |].
  split; [exact Htrace_miss |]. now split.
Qed.

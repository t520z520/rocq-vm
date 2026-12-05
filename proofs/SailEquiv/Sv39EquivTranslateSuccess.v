From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun Sv39Equiv
  Sv39EquivPteRead Sv39EquivWalkRun Sv39EquivWalkBody Sv39TranslateWrapper
  Sv39EquivAddress Sv39EquivCanonical Sv39EquivTranslateFault Sv39EquivTranslateReturn
  Sv39EquivTlbFill.

Import ListNotations Sv39Equiv Sv39EquivAddress Sv39EquivWalkRun.
Open Scope Z_scope.

(** The successful Svade path needs the leaf's existing A/D bits and
    performs the generated TLB fill after completing the walk. *)
Theorem sail_translate_tlb_miss_sv39_success_from_walk base size asid vmid table vpn
    access priv vm_access mxr sum s ram s' (out : ST.PTW_Output 39) t_walk t_fill :
  sv39_permission_access vm_access access ->
  pte_A (ST.PTW_Output_pte out) = true ->
  (vm_access = AccStore -> pte_D (ST.PTW_Output_pte out) = true) ->
  sail_run (registers_and_pte_reads base size)
    (Sail.pt_walk 39 vpn access priv mxr sum table 2 false ST.S_Stage tt)
    (s, ram) (Values.Ok (out, tt)) (s, ram) t_walk ->
  sail_run (registers_and_pte_reads base size)
    (Sail.add_to_TLB 39 asid vmid vpn (ST.PTW_Output_ppn out) (ST.PTW_Output_pte out)
      (ST.PTW_Output_pteAddr out) (ST.PTW_Output_pbmt out) (ST.PTW_Output_level out)
      (ST.PTW_Output_global out) ST.S_Stage)
    (s, ram) tt (s', ram) t_fill ->
  sail_run (registers_and_pte_reads base size)
    (Sail.translate_TLB_miss 39 asid vmid table vpn access priv mxr sum ST.S_Stage tt)
    (s, ram) (Values.Ok (ST.PTW_Output_ppn out, ST.PTW_Output_pbmt out, tt))
    (s', ram) (t_walk ++ t_fill).
Proof.
  intros Haccess HA HD Hwalk Hfill.
  pose proof (sail_sv39_ad_check (ST.PTW_Output_pteAddr out) vm_access access
    (ST.PTW_Output_pte out) Haccess) as Hcheck.
  assert (Had : (pte_A (ST.PTW_Output_pte out) &&
    match vm_access with
    | AccStore | AccAMO => pte_D (ST.PTW_Output_pte out)
    | _ => true
    end)%bool = true).
  { destruct Haccess; cbn [andb]; rewrite HA; auto. }
  rewrite Had in Hcheck.
  unfold Sail.translate_TLB_miss.
  eapply sail_run_bind; [exact Hwalk |].
  destruct out. cbn beta iota zeta in *.
  cbn [ST.PTW_Output_pteAddr ST.PTW_Output_pte] in Hcheck.
  lazymatch goal with
  | |- sail_run _ (ST.Defs.bind ?update _) _ _ _ _ =>
    replace update with (ST.returnM (@Values.Ok (option word64) ST.PTW_Error None))
      by (symmetry; exact Hcheck)
  end.
  change (ST.Defs.bind (ST.returnM (@Values.Ok (option word64) ST.PTW_Error None)) ?k)
    with (k (Values.Ok None)).
  rewrite <- (app_nil_r t_fill).
  eapply sail_run_bind; [exact Hfill | constructor].
Qed.

Local Lemma sv39_success_read_leaf_permissions cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte :
  sv39_success_walk_reads cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte ->
  pte_superpage_aligned (level_of_nat leaf_level) leaf_pte = true /\
  pte_A leaf_pte = true /\ (vm_access = AccStore -> pte_D leaf_pte = true).
Proof.
  induction 1 as [level table pte Hbus Hshape Hleaf Halign Hallow |]; [|assumption].
  split; [exact Halign |].
  unfold pte_check_perm in Hallow.
  apply Bool.andb_true_iff in Hallow as [_ Had].
  apply Bool.andb_true_iff in Had as [HA HD].
  split; [exact HA | intros ->; exact HD].
Qed.

(** Register runs and non-virtual wrapper for either successful TLB branch. *)
Theorem sail_sv39_translateAddr_success_from_translate cs eff base size va s ram s'
    access priv ppn pbmt t_translate :
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv eff priv ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) s))
    (MachineWord.N_to_word 1 1) = true ->
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) =
    MachineWord.N_to_word 2 2 ->
  (priv = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  forall vm_access,
  sv39_permission_access vm_access access ->
  sail_run (registers_and_pte_reads base size)
    (Sail.translate 39 (satp_asid (csr_satp cs)) (Sail.zeros' 14)
      (Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs))) (va_vpn va) access priv
      (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit) ST.S_Stage tt)
    (s, ram) (Values.Ok (ppn, pbmt, tt)) (s', ram) t_translate ->
  exists tr, sail_run (registers_and_pte_reads base size)
    (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram)
    (Values.Ok (ST.Physaddr (sail_final_paddr ppn va), pbmt, tt)) (s', ram) tr /\
    ptw_read_txns base size tr = ptw_read_txns base size t_translate.
Proof.
  intros Hactive Hcanonical Hpriv Hsatp Hstatus Hmisa Hsxl Huser vm_access Haccess Htranslate.
  destruct (s_stage_asid_run base size s ram cs Hsatp) as [t_asid [Hasid Hasid_trace]].
  destruct (s_stage_root_run base size s ram cs Hsatp) as [t_root [Hroot Hroot_trace]].
  destruct (s_stage_mstatus_runs base size s ram cs Hstatus)
    as [t_mxr [t_sum [Hmxr [Hsum [Hmxr_trace Hsum_trace]]]]].
  pose proof (sail_translate_stage_sv39_success_from_translate base size va access priv s ram
    s' ram _ _ _ _ _ ppn pbmt t_asid [] t_mxr t_sum t_root t_translate Hcanonical
    Hasid (s_stage_vmid_run base size s ram) Hmxr Hsum Hroot Htranslate) as Hstage.
  destruct (sail_sv39_mode_from_registers base size s ram cs eff priv Hpriv Hactive
    Hsatp Hmisa Hsxl) as [t_mode [Hmode Hmode_trace]].
  destruct (sail_sv39_svukte_unqualified base size s ram eff priv access Hpriv Huser)
    as [t_ukte [Hukte Hukte_trace]].
  eexists. split.
  - eapply sail_translateAddr_sv39_success_from_stage;
      [exact Hpriv | exact Haccess | exact Hmode | exact Hukte | exact Hstage].
  - rewrite !ptw_read_txns_app. cbn [ptw_read_txns flat_map].
    now rewrite Hmode_trace, Hukte_trace, Hasid_trace, Hmxr_trace, Hsum_trace, Hroot_trace.
Qed.

(** For a canonical S-stage TLB miss, a successful checked walk results in
    the same physical address and PTE reads. The endpoints include the
    concrete Sail slot write and RocqVM's abstract TLB insertion. *)
Theorem sv39_translate_canonical_success_global_agrees_on_miss cfg cs tlb vm_priv vm_access
    base size va s ram access priv txns leaf_level leaf_pte :
  let eff := effective_priv cs vm_priv vm_access in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  let asid := satp_asid (csr_satp cs) in
  let pa := pte_compose_paddr (level_of_nat leaf_level) leaf_pte va in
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
    (TransOk pa ({[BuildTlbEntry asid (va_vpn va) (level_of_nat leaf_level) leaf_pte
      (ptw_trace_global txns)]} ∪ tlb)) /\
  exists tr pte_addr global,
    let s' := sail_sv39_tlb_fill_regs s asid (Sail.zeros' 14) (va_vpn va)
      (sail_sv39_leaf_ppn leaf_level va leaf_pte) leaf_pte pte_addr ST.PBMT_PMA
      (Z.of_nat leaf_level) global in
    sail_run (registers_and_pte_reads base size)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram)
      (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', ram) tr /\
    ptw_read_txns base size tr = txns /\
    global = sv39_walk_has_global txns.
Proof.
  intros eff table asid pa Hactive Hcanonical Hpriv Haccess Hsatp Hstatus Hslot
    Hmisa Hsxl Huser Hsse Hpbmt Hreads.
  destruct (sv39_success_read_leaf_permissions _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hreads)
    as [Halign [HA HD]].
  destruct (sv39_success_walk_entry_fields_and_global_agree cfg cs eff vm_access base size va s ram
    2%nat table txns leaf_level leaf_pte access priv ltac:(lia) Hpriv Haccess Hsse Hpbmt Hreads)
    as [Hvm [t_walk [out [Hwalk [Hwalk_trace [Hpte [Hlevel [Hpa [Hpbmt_out [Hppn Hglobal]]]]]]]]]].
  split.
  { eapply Trans_PtwOk; [exact Hactive | exact Hcanonical |].
    pose proof (sail_satp_ppn_eq (csr_satp cs)) as Hroot_ppn.
    unfold to_sail_word in Hroot_ppn. unfold table in Hvm.
    now rewrite Hroot_ppn in Hvm. }
  destruct (sail_sv39_add_to_tlb_run base size s ram asid (Sail.zeros' 14) (va_vpn va)
    (ST.PTW_Output_ppn out) (ST.PTW_Output_pte out) (ST.PTW_Output_pteAddr out)
    (ST.PTW_Output_pbmt out) (ST.PTW_Output_level out) (ST.PTW_Output_global out))
    as [t_fill [Hfill Hfill_trace]].
  pose proof (sail_translate_tlb_miss_sv39_success_from_walk base size asid (Sail.zeros' 14)
    table (va_vpn va) access priv vm_access _ _ s ram _ out t_walk t_fill Haccess
    ltac:(now rewrite Hpte) ltac:(now rewrite Hpte) Hwalk Hfill) as Hmiss.
  destruct (s_stage_tlb_misses_run base size s ram asid (Sail.zeros' 14) (va_vpn va) Hslot)
    as [t_lookup [Hlookup Hlookup_trace]].
  destruct (s_stage_miss_event_run base size s ram) as [t_event [Hevent Hevent_trace]].
  pose proof (s_stage_translate_from_miss _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hlookup Hevent Hmiss) as Htranslate.
  destruct (sail_sv39_translateAddr_success_from_translate cs eff base size va s ram _ access priv
    _ _ _ Hactive Hcanonical Hpriv Hsatp Hstatus Hmisa Hsxl Huser vm_access Haccess Htranslate)
    as [tr [Hrun Htrace]].
  rewrite Hpa, Hpbmt_out, Hppn, Hpte, Hlevel in Hrun.
  exists tr, (ST.PTW_Output_pteAddr out), (ST.PTW_Output_global out).
  split; [exact Hrun |]. split; [|exact Hglobal].
  rewrite Htrace, !ptw_read_txns_app.
  now rewrite Hlookup_trace, Hevent_trace, Hwalk_trace, Hfill_trace, app_nil_r.
Qed.

Theorem sv39_translate_canonical_success_agrees_on_miss cfg cs tlb vm_priv vm_access
    base size va s ram access priv txns leaf_level leaf_pte :
  let eff := effective_priv cs vm_priv vm_access in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  let asid := satp_asid (csr_satp cs) in
  let pa := pte_compose_paddr (level_of_nat leaf_level) leaf_pte va in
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
    (TransOk pa ({[BuildTlbEntry asid (va_vpn va) (level_of_nat leaf_level) leaf_pte
      (ptw_trace_global txns)]} ∪ tlb)) /\
  exists tr pte_addr global,
    let s' := sail_sv39_tlb_fill_regs s asid (Sail.zeros' 14) (va_vpn va)
      (sail_sv39_leaf_ppn leaf_level va leaf_pte) leaf_pte pte_addr ST.PBMT_PMA
      (Z.of_nat leaf_level) global in
    sail_run (registers_and_pte_reads base size)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram)
      (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', ram) tr /\
    ptw_read_txns base size tr = txns.
Proof.
  intros eff table asid pa Hactive Hcanonical Hpriv Haccess Hsatp Hstatus Hslot
    Hmisa Hsxl Huser Hsse Hpbmt Hreads.
  destruct (sv39_translate_canonical_success_global_agrees_on_miss cfg cs tlb vm_priv vm_access
    base size va s ram access priv txns leaf_level leaf_pte Hactive Hcanonical Hpriv
    Haccess Hsatp Hstatus Hslot Hmisa Hsxl Huser Hsse Hpbmt Hreads)
    as [Hvm [tr [pte_addr [global [Hrun [Htrace _]]]]]].
  split; [exact Hvm |]. exists tr, pte_addr, global. now split.
Qed.

Theorem sv39_translate_canonical_success_agrees cfg cs tlb vm_priv vm_access
    base size va s ram access priv txns leaf_level leaf_pte :
  let eff := effective_priv cs vm_priv vm_access in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  let asid := satp_asid (csr_satp cs) in
  let pa := pte_compose_paddr (level_of_nat leaf_level) leaf_pte va in
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv eff priv ->
  sv39_permission_access vm_access access ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
  vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
    (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage) = None ->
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
    (TransOk pa ({[BuildTlbEntry asid (va_vpn va) (level_of_nat leaf_level) leaf_pte
      (ptw_trace_global txns)]} ∪ tlb)) /\
  exists tr pte_addr global,
    let s' := sail_sv39_tlb_fill_regs s asid (Sail.zeros' 14) (va_vpn va)
      (sail_sv39_leaf_ppn leaf_level va leaf_pte) leaf_pte pte_addr ST.PBMT_PMA
      (Z.of_nat leaf_level) global in
    sail_run (registers_and_pte_reads base size)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram)
      (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', ram) tr /\
    ptw_read_txns base size tr = txns.
Proof.
  intros. eapply sv39_translate_canonical_success_agrees_on_miss; eauto using s_stage_tlb_misses_empty.
Qed.

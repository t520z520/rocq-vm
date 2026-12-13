From Stdlib Require Import List ZArith Bool.
From stdpp Require Import gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Bitfield SailBareTranslate.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamReadAdapter Sv39EquivPteRead
  Sv39EquivAddress Sv39EquivValidity Sv39EquivPtw Sv39EquivWalkRun Sv39EquivWalkBody
  Sv39TranslateWrapper Sv39EquivAdFault Sv39EquivCanonical Sv39EquivTranslateFault
  Sv39EquivVmHitFault Sv39EquivTlbHit Sv39EquivTlbHitBody.

Import ListNotations Sv39EquivPteRead Sv39EquivAddress Sv39EquivValidity
  Sv39EquivPtw Sv39EquivWalkRun.
Open Scope Z_scope.

Local Lemma sv39_tlb_get_pte_full ent :
  Sail.tlb_get_pte 8 ent = ST.TLB_Entry_pte ent.
Proof.
  unfold Sail.tlb_get_pte, subrange_vec_dec. rewrite !autocast_refl.
  unfold to_word_idx, MachineWord.slice. rewrite MachineWord.cast_idx_refl.
  apply Bitfield.extract_all.
Qed.

Local Lemma sv39_hit_register_run base size ram A (m : ST.M A) s x tr :
  sail_run (with_registers reject_effects) m s x s tr ->
  sail_run (registers_and_pte_reads base size) m (s, ram) x (s, ram) tr /\
  ptw_read_txns base size tr = [].
Proof.
  intro Hrun. split.
  - apply (sail_run_embed (with_registers reject_effects)
      (registers_and_pte_reads base size) (fun s => (s, ram))); [|exact Hrun].
    intros T oc st ans st' H. destruct oc; try discriminate H;
      cbn [with_registers registers_and_pte_reads with_pte_ram_reads
        registers_and_ram_reads with_registers_and_bus] in *;
      injection H as <- <-; reflexivity.
  - induction Hrun as [|T oc k st value sm result finish trace Hhandle Hrun IH].
    + reflexivity.
    + destruct oc; try discriminate Hhandle; exact IH.
Qed.

(** Sail checks ordinary permissions before A/D. Both failing branches
    leave the TLB, registers, and RAM unchanged and issue no PTE reads. *)
Theorem sail_sv39_tlb_hit_body_fault base size s ram cs vm_priv vm_access priv access
    asid vmid vpn index ent (pte : word64) :
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  ST.TLB_Entry_pte ent = pte ->
  pte_is_valid_shape pte = true ->
  pte_is_leaf pte = true ->
  pte_check_perm cs vm_priv vm_access pte = false ->
  exists fault tr,
    fault = (if pte_check_perm cs vm_priv vm_access (sv39_pte_with_ad pte)
      then ST.PTW_PTE_Needs_Update tt else ST.PTW_No_Permission tt) /\
    sail_run (registers_and_pte_reads base size)
      (Sail.translate_TLB_hit 39 asid vmid vpn access priv
        (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
        index ent ST.S_Stage tt)
      (s, ram) (Values.Err (fault, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intros Hpriv Haccess Hsse Hpbmt Hpte Hshape Hleaf Hdeny.
  pose proof (sail_sv39_permission_eq_ignoring_ad cs priv vm_priv access vm_access pte
    Hpriv Haccess Hshape) as Hperm.
  rewrite sv39_pte_check_perm_factors_ad in Hdeny.
  set (allow_without_ad := pte_check_perm cs vm_priv vm_access (sv39_pte_with_ad pte)) in *.
  set (fault := if allow_without_ad then ST.PTW_PTE_Needs_Update tt
                else ST.PTW_No_Permission tt).
  destruct (pte_is_invalid_sail_run pte s Hsse Hpbmt) as [tr Hvalid].
  rewrite sail_invalid_profile_core_eq in Hvalid.
  unfold vm_pte_valid in Hvalid. rewrite Hshape, Hleaf in Hvalid.
  change (negb true) with false in Hvalid.
  exists fault, tr. split; [reflexivity |].
  apply sv39_hit_register_run.
  unfold Sail.translate_TLB_hit. cbn beta zeta.
  change (Sail.tlb_get_pte _ ent) with (Sail.tlb_get_pte 8 ent).
  rewrite sv39_tlb_get_pte_full, Hpte.
  rewrite <- (app_nil_r tr).
  eapply sail_run_bind with (v := false); [exact Hvalid |]. cbn beta iota.
  lazymatch goal with
  | |- sail_run _ (ST.Defs.bind ?guard _) _ _ _ _ =>
    replace guard with (ST.returnM (if allow_without_ad then ST.PTE_Check_Success tt
      else ST.PTE_Check_Failure (tt, ST.PTE_No_Permission tt))) by (symmetry; exact Hperm)
  end.
  rewrite SailBareTranslate.bind_return. unfold fault.
  destruct allow_without_ad; cbn beta iota.
  2: constructor.
  pose proof (sail_sv39_ad_check (ST.TLB_Entry_pteAddr ent) vm_access access pte Haccess)
    as Hupdate.
  change (pte_A pte && (match vm_access with
    | AccStore | AccAMO => pte_D pte
    | _ => true
    end) = false)%bool in Hdeny.
  rewrite Hdeny in Hupdate.
  lazymatch goal with
  | |- sail_run _ (ST.Defs.bind ?update _) _ _ _ _ =>
    replace update with (ST.returnM
      (@Values.Err (option word64) ST.PTW_Error (ST.PTW_PTE_Needs_Update tt)))
      by (symmetry; exact Hupdate)
  end.
  constructor.
Qed.

(** The S-stage fault suffix adds only register reads to the translation. *)
Theorem sail_sv39_translateAddr_fault_from_translate cs eff base size va s ram access priv
    fault context t_translate :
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
    (s, ram) (Values.Err (fault, tt)) (s, ram) t_translate ->
  Sail.build_exception_context (ST.Virtaddr va) (Sail.zeros' 64) access fault ST.S_Stage =
    ST.returnM context ->
  exists tr, sail_run (registers_and_pte_reads base size)
    (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram)
    (Values.Err (context, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = ptw_read_txns base size t_translate.
Proof.
  intros Hactive Hcanonical Hpriv Hsatp Hstatus Hmisa Hsxl Huser vm_access Haccess Htranslate Hcontext.
  destruct (s_stage_asid_run base size s ram cs Hsatp) as [t_asid [Hasid Hasid_trace]].
  destruct (s_stage_root_run base size s ram cs Hsatp) as [t_root [Hroot Hroot_trace]].
  destruct (s_stage_mstatus_runs base size s ram cs Hstatus)
    as [t_mxr [t_sum [Hmxr [Hsum [Hmxr_trace Hsum_trace]]]]].
  assert (Hvalid : @Sail.translate_validate_address 64 va 39 ST.S_Stage =
      Values.Ok (bv_extract 0 39 va)).
  { now rewrite sail_sv39_validate_address, Hcanonical. }
  pose proof (sail_translate_stage_sv39_fault_from_translate base size va (bv_extract 0 39 va)
    access priv s ram _ _ _ _ _ fault t_asid [] t_mxr t_sum t_root t_translate Hvalid
    Hasid (s_stage_vmid_run base size s ram) Hmxr Hsum Hroot
    ltac:(now rewrite sail_sv39_validated_vpn)) as Hstage.
  destruct (sail_sv39_mode_from_registers base size s ram cs eff priv Hpriv Hactive
    Hsatp Hmisa Hsxl) as [t_mode [Hmode Hmode_trace]].
  destruct (sail_sv39_svukte_unqualified base size s ram eff priv access Hpriv Huser)
    as [t_ukte [Hukte Hukte_trace]].
  eexists. split.
  - eapply sail_translateAddr_s_stage_from_vs_stage; try eassumption.
    + eapply sail_translate_vs_stage_sv39_from_stage; [exact Hpriv | exact Hmode | exact Hstage].
    + exists context. split; [reflexivity |]. rewrite Hcontext. constructor.
  - rewrite !ptw_read_txns_app. cbn [ptw_read_txns flat_map].
    now rewrite Hmode_trace, Hukte_trace, Hasid_trace, Hmxr_trace, Hsum_trace, Hroot_trace, app_nil_r.
Qed.

(** Compare the page-fault code and address for a denied access through the
    selected Sail slot and its corresponding RocqVM cache entry. *)
Theorem sv39_translate_cached_fault_agrees cfg cs tlb vm_priv vm_access
    base size va s ram access priv e sent :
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
  e ∈ tlb ->
  R_sv39_tlb_hit_entry e sent ->
  vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
    (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage) = Some sent ->
  tlb_entry_matches_va e asid va = true ->
  pte_is_valid_shape (tlb_pte e) = true ->
  pte_is_leaf (tlb_pte e) = true ->
  pte_check_perm cs eff vm_access (tlb_pte e) = false ->
  translate_addr cfg cs tlb vm_priv vm_access va [] (TransFault (page_fault_exc vm_access)) /\
  exists tr context,
    sail_run (registers_and_pte_reads base size)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram)
      (Values.Err (context, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = [] /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code (page_fault_exc vm_access)) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false /\
    (exists fault,
      Sail.build_exception_context (ST.Virtaddr va) (Sail.zeros' 64) access fault ST.S_Stage =
        ST.returnM context).
Proof.
  intros eff asid Hactive Hcanonical Hpriv Haccess Hsatp Hstatus Hmisa Hsxl Huser Hsse Hpbmte
    Hin Hentry Hslot Hmatch Hshape Hleaf Hdeny.
  destruct Hentry as [Hentry Hpte _ _ Hcached_global].
  split.
  { eapply Trans_TlbHitFault; eassumption. }
  destruct (sail_sv39_tlb_lookup_agrees base size s ram e sent asid (Sail.zeros' 14) va
    (va_vpn va) Hentry (or_introl Hcached_global) Hslot eq_refl Hmatch) as [t_lookup [Hlookup Hlookup_trace]].
  destruct (sail_sv39_tlb_hit_body_fault base size s ram cs eff vm_access priv access
    asid (Sail.zeros' 14) (va_vpn va) (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage) sent
    (tlb_pte e) Hpriv Haccess Hsse Hpbmte Hpte Hshape Hleaf Hdeny)
    as [fault [t_hit [Hfault [Hhit Hhit_trace]]]].
  pose proof (sail_translate_sv39_from_tlb_hit _ _ _ _
    (Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs))) _ _ _ _ _ _ _ _ _ _ _ _
    Hlookup Hhit) as Htranslate.
  assert (Hcontext : exists context,
    Sail.build_exception_context (ST.Virtaddr va) (Sail.zeros' 64) access fault ST.S_Stage =
      ST.returnM context /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code (page_fault_exc vm_access)) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false).
  { rewrite Hfault.
    destruct (pte_check_perm cs eff vm_access (sv39_pte_with_ad (tlb_pte e))).
    - now apply sail_sv39_ad_fault_exception_context.
    - apply (sail_sv39_fault_exception_context va access vm_access (ST.PTW_No_Permission tt)
        (Sail.zeros' 64) Haccess). auto. }
  destruct Hcontext as [context [Hbuild [Hcode [Hva Hgva]]]].
  destruct (sail_sv39_translateAddr_fault_from_translate cs eff base size va s ram access priv
    fault context _ Hactive Hcanonical Hpriv Hsatp Hstatus Hmisa Hsxl Huser vm_access Haccess
    Htranslate Hbuild) as [tr [Hrun Htrace]].
  exists tr, context. repeat split; try assumption.
  - now rewrite Htrace, ptw_read_txns_app, Hlookup_trace, Hhit_trace.
  - now exists fault.
Qed.

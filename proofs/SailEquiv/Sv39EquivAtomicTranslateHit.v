(** * Generated Sv39 address translation for cached LR and SC accesses *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  Sv39EquivPteRead Sv39EquivWalkRun Sv39EquivWalkBody Sv39EquivAddress Sv39EquivPtw
  Sv39Equiv Sv39EquivCanonical Sv39EquivTranslateFault
  Sv39EquivTlbHit Sv39EquivTlbHitBody Sv39EquivTranslateSuccess Sv39EquivTranslateReturn
  Sv39EquivAtomicPermission Sv39EquivAtomicTlbHit.

Import ListNotations Sv39Equiv Sv39EquivAddress Sv39EquivPtw Sv39EquivWalkRun.
Open Scope Z_scope.

Local Theorem sail_translateAddr_sv39_atomic_from_vs_stage base size va s ram s' ram'
    vm_priv priv vm_access access pa pbmt t_mode t_ukte t_stage :
  sv39_permission_priv vm_priv priv ->
  sv39_atomic_permission_access vm_access access ->
  sail_run (registers_and_pte_reads base size) (Sail.satp_mode priv)
    (s, ram) ST.Sv39 (s, ram) t_mode ->
  sail_run (registers_and_pte_reads base size)
    (Sail.is_svukte_qualified access priv ST.Sv39) (s, ram) false (s, ram) t_ukte ->
  sail_run (registers_and_pte_reads base size) (Sail.translate_vs_stage va access priv)
    (s, ram) (Values.Ok (pa, pbmt, tt)) (s', ram') t_stage ->
  sail_run (registers_and_pte_reads base size) (Sail.translateAddr va access priv)
    (s, ram) (Values.Ok (ST.Physaddr pa, pbmt, tt)) (s', ram') (t_mode ++ t_ukte ++ t_stage).
Proof.
  intros Hpriv Haccess Hmode Hukte Hstage.
  unfold Sail.translateAddr. cbn beta zeta.
  assert (Hnonvirtual : (Instances.generic_eq priv ST.VirtualSupervisor ||
      Instances.generic_eq priv ST.VirtualUser)%bool = false) by (destruct Hpriv; reflexivity).
  rewrite Hnonvirtual. cbn iota.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hmode |].
  cbn beta.
  assert (Hshadow : Sail.is_shadow_stack_access access = ST.returnM false).
  { destruct Haccess; reflexivity. }
  rewrite Hshadow, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. rewrite mr_seq_return.
  unfold ST.Defs.and_boolM at 1.
  eapply run_lift_then_catch2; [intros; reflexivity | exact Hukte |].
  cbn beta iota zeta. rewrite mr_bind_returnm. cbn beta iota zeta.
  rewrite <- (app_nil_r t_stage).
  eapply run_lift_then_catch; [intros; reflexivity | exact Hstage | constructor].
Qed.

Theorem sail_sv39_translateAddr_atomic_from_translate cs eff base size va s ram s'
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
  sv39_atomic_permission_access vm_access access ->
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
  - eapply sail_translateAddr_sv39_atomic_from_vs_stage;
      [exact Hpriv | exact Haccess | exact Hmode | exact Hukte |].
    eapply sail_translate_vs_stage_sv39_stateful_from_stage;
      [exact Hpriv | exact Hmode | exact Hstage].
  - rewrite !ptw_read_txns_app. cbn [ptw_read_txns flat_map].
    now rewrite Hmode_trace, Hukte_trace, Hasid_trace, Hmxr_trace, Hsum_trace, Hroot_trace.
Qed.

Theorem sv39_translate_atomic_cached_success_agrees cfg cs tlb vm_priv vm_access
    base size va s ram access priv e sent :
  let eff := effective_priv cs vm_priv vm_access in
  let asid := satp_asid (csr_satp cs) in
  let pa := pte_compose_paddr (tlb_level e) (tlb_pte e) va in
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv eff priv ->
  sv39_atomic_permission_access vm_access access ->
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
  pte_check_perm cs eff vm_access (tlb_pte e) = true ->
  translate_addr cfg cs tlb vm_priv vm_access va [] (TransOk pa tlb) /\
  exists tr, sail_run (registers_and_pte_reads base size)
    (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram)
    (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intros eff asid pa Hactive Hcanonical Hpriv Haccess Hsatp Hstatus Hmisa Hsxl Huser Hsse Hpbmte
    Hin Hentry Hslot Hmatch Hshape Hleaf Hallow.
  pose proof (sail_sv39_tlb_hit_paddr_agrees e sent va Hentry) as Hpa.
  destruct Hentry as [Hentry Hpte _ Hpbmt Hcached_global].
  split.
  { eapply Trans_TlbHitOk; eassumption. }
  destruct (sail_sv39_tlb_lookup_agrees base size s ram e sent asid (Sail.zeros' 14) va
    (va_vpn va) Hentry (or_introl Hcached_global) Hslot eq_refl Hmatch) as [t_lookup [Hlookup Hlookup_trace]].
  destruct (sail_sv39_atomic_tlb_hit_body_success base size s ram cs eff vm_access priv access
    asid (Sail.zeros' 14) (va_vpn va) (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage) sent
    (tlb_pte e) Hpriv Haccess Hsse Hpbmte Hpte Hshape Hleaf Hallow) as [t_hit [Hhit Hhit_trace]].
  pose proof (sail_translate_sv39_from_tlb_hit _ _ _ _
    (Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs))) _ _ _ _ _ _ _ _ _ _ _ _
    Hlookup Hhit) as Htranslate.
  destruct (sail_sv39_translateAddr_atomic_from_translate cs eff base size va s ram s access priv
    _ _ _ Hactive Hcanonical Hpriv Hsatp Hstatus Hmisa Hsxl Huser vm_access Haccess Htranslate)
    as [tr [Hrun Htrace]].
  unfold Sail.tlb_get_pbmt in Hrun. rewrite Hpa, Hpbmt in Hrun.
  exists tr. split; [exact Hrun |]. now rewrite Htrace, ptw_read_txns_app, Hlookup_trace, Hhit_trace.
Qed.

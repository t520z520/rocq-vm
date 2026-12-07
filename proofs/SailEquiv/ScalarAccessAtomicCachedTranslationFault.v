(** * Replay of cached Sv39 translation faults for atomic data accesses *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  HartStateEquiv MachineRegisterEquiv ScalarAccessDirectTranslationCache ScalarAccessAtomicNoncanonicalFault ScalarAccessOrdinaryTrapHandler
  Sv39Equiv Sv39EquivValidity Sv39EquivValidityRun Sv39EquivPteRead Sv39EquivPtw
  Sv39EquivWalkRun Sv39EquivWalkBody Sv39TranslateWrapper Sv39EquivAdFault
  Sv39EquivVmHitFault Sv39EquivTlbHitFault Sv39EquivTlbHit Sv39EquivTlbHitBody
  Sv39EquivCanonical Sv39EquivAddress Sv39EquivTranslateFault
  Sv39EquivAtomicPermission Sv39EquivAtomicTlbHit.
From RocqVMProofs.SailEquiv Require SailBareTranslate.

Import ListNotations Sv39Equiv Sv39EquivValidity Sv39EquivValidityRun
  Sv39EquivPteRead Sv39EquivPtw Sv39EquivWalkRun Sv39EquivAddress.
Open Scope Z_scope.

Local Lemma sail_sv39_atomic_permission_eq_ignoring_ad cs priv vm_priv access vm_access pte :
  sv39_permission_priv vm_priv priv ->
  sv39_atomic_permission_access vm_access access ->
  pte_is_valid_shape pte = true ->
  Sail.check_PTE_permission access priv ST.S_Stage
    (bv_bit (csr_mstatus cs) mstatus_MXR_bit)
    (bv_bit (csr_mstatus cs) mstatus_SUM_bit) (flags_of pte) (ext_of pte) tt =
    ST.returnM (if pte_check_perm cs vm_priv vm_access (sv39_pte_with_ad pte)
      then ST.PTE_Check_Success tt
      else ST.PTE_Check_Failure (tt, ST.PTE_No_Permission tt)).
Proof.
  intros Hpriv Haccess Hshape.
  assert (Hshape_ad : pte_is_valid_shape (sv39_pte_with_ad pte) = true).
  { unfold pte_is_valid_shape, pte_reserved_zero, pte_V, pte_R, pte_W in *.
    rewrite Sv39EquivAdFault.sv39_pte_with_ad_reserved, !Sv39EquivAdFault.sv39_pte_with_ad_low by lia.
    exact Hshape. }
  assert (HA : pte_A (sv39_pte_with_ad pte) = true).
  { unfold pte_A. rewrite Sv39EquivAdFault.sv39_pte_with_ad_bit.
    change (bv_bit (Z_to_bv 64 0xc0) 6) with true. apply orb_true_r. }
  assert (HD : (vm_access = AccStore \/ vm_access = AccAMO) -> pte_D (sv39_pte_with_ad pte) = true).
  { intros _. unfold pte_D. rewrite Sv39EquivAdFault.sv39_pte_with_ad_bit.
    change (bv_bit (Z_to_bv 64 0xc0) 7) with true. apply orb_true_r. }
  rewrite <- (sail_sv39_atomic_permission_eq cs priv vm_priv access vm_access
    (sv39_pte_with_ad pte) Hpriv Haccess Hshape_ad HA HD).
  unfold Sail.check_PTE_permission, flags_of. cbn beta zeta.
  rewrite !pte_U_eq, !pte_R_eq, !pte_W_eq, !pte_X_eq.
  unfold pte_U, pte_R, pte_W, pte_X.
  now rewrite !Sv39EquivAdFault.sv39_pte_with_ad_low by lia.
Qed.

Local Lemma sail_sv39_atomic_tlb_hit_body_fault base size s ram cs vm_priv vm_access priv access
    asid vmid vpn index ent (pte : word64) :
  sv39_permission_priv vm_priv priv ->
  sv39_atomic_permission_access vm_access access ->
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
  pose proof (sail_sv39_atomic_permission_eq_ignoring_ad cs priv vm_priv access vm_access pte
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
  apply Sv39EquivTlbHitFault.sv39_hit_register_run.
  unfold Sail.translate_TLB_hit. cbn beta zeta.
  change (Sail.tlb_get_pte _ ent) with (Sail.tlb_get_pte 8 ent).
  rewrite Sv39EquivTlbHitFault.sv39_tlb_get_pte_full, Hpte.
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
  pose proof (sail_sv39_atomic_ad_check (ST.TLB_Entry_pteAddr ent) vm_access access pte Haccess)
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

Local Lemma sail_sv39_translateAddr_atomic_fault_from_translate cs eff base size va s ram access priv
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
  sv39_atomic_permission_access vm_access access ->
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
  assert (Hshadow : Sail.is_shadow_stack_access access = ST.returnM false).
  { destruct Haccess; reflexivity. }
  pose proof (sail_translate_vs_stage_sv39_from_stage base size (ST.Virtaddr va) s ram eff priv access _ _ _
    Hpriv Hmode Hstage) as Hvs.
  eexists. split.
  - exact (ScalarAccessAtomicNoncanonicalFault.scalar_sail_translate_unshadowed_s_stage_fault
      _ _ _ _ _ _ _ _ _ _ _ fault context Hpriv Hshadow Hmode Hukte Hvs Hcontext).
  - rewrite !ptw_read_txns_app. cbn [ptw_read_txns flat_map].
    now rewrite Hmode_trace, Hukte_trace, Hasid_trace, Hmxr_trace, Hsum_trace, Hroot_trace, !app_nil_r.
Qed.

Definition scalar_atomic_cached_page_fault_type (access : AccessType) : ST.ExceptionType :=
  match access with
  | AccFetch => ST.E_Fetch_Page_Fault tt
  | AccLoad => ST.E_Load_Page_Fault tt
  | AccStore | AccAMO => ST.E_SAMO_Page_Fault tt
  end.

Local Lemma scalar_atomic_cached_page_fault_context va vm_access access (allow_without_ad : bool) :
  sv39_atomic_permission_access vm_access access ->
  Sail.build_exception_context (ST.Virtaddr va) (Sail.zeros' 64) access
    (if allow_without_ad then ST.PTW_PTE_Needs_Update tt else ST.PTW_No_Permission tt)
    ST.S_Stage =
  ST.returnM (scalar_address_exception_context (scalar_atomic_cached_page_fault_type vm_access) va).
Proof.
  intro Haccess.
  assert (Hextend : @Sail.zero_extend' 64 64 va = va).
  { change (bv_zero_extend 64 va = va). apply bv_zero_extend_idemp. }
  destruct Haccess, allow_without_ad;
    lazymatch goal with
    | |- _ = ST.returnM (scalar_address_exception_context ?exception va) =>
        change (ST.returnM (scalar_address_exception_context exception (@Sail.zero_extend' 64 64 va)) =
          ST.returnM (scalar_address_exception_context exception va));
        now rewrite Hextend
    end.
Qed.

(** Failed permissions on a cache hit translate to the architectural page
    fault with the original virtual address. Neither memory nor registers
    change during the translation, and the PTE-read projection is empty. *)
Theorem scalar_sv39_cached_atomic_fault_from_direct_translation_cache bcfg cfg h s rom ram
    vm_access va access priv e :
  let cs := hart_csr h in
  let tlb := hart_tlb h in
  let vm_priv := hart_priv h in
  let eff := effective_priv cs vm_priv vm_access in
  let asid := satp_asid (csr_satp cs) in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  let ctx := scalar_address_exception_context (scalar_atomic_cached_page_fault_type vm_access) va in
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv eff priv ->
  sv39_atomic_permission_access vm_access access ->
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
  tlb_direct_lookup tlb asid va = Some e ->
  pte_check_perm cs eff vm_access (tlb_pte e) = false ->
  translate_addr_direct cfg cs tlb vm_priv vm_access va [] (TransFault (page_fault_exc vm_access)) /\
  exists trace,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, mem)
      (Values.Err (ctx, tt)) (s, mem) trace /\
    ptw_read_txns base size trace = [].
Proof.
  intros cs tlb vm_priv eff asid base size mem ctx Hrel Hcache Hactive Hcanon Hpriv Haccess
    Hmisa Hsxl Huser Hsse Hpbmt Hlookup Hdeny.
  split; [eapply TransDirect_TlbHitFault; eassumption|].
  destruct (scalar_direct_cache_hit_facts tlb s asid va e Hcache Hlookup)
    as (_ & Hmatch & Hshape & Hleaf & sent & Hentry & Hslot).
  destruct Hentry as [Hentry Hpte _ _ Hcached_global].
  destruct (sail_sv39_tlb_lookup_agrees base size s ram e sent asid (Sail.zeros' 14) va
    (va_vpn va) Hentry (or_introl Hcached_global) Hslot eq_refl Hmatch)
    as (tlookup & Htlb_lookup & Hlookup_trace).
  destruct (sail_sv39_atomic_tlb_hit_body_fault base size s ram cs eff vm_access priv access
    asid (Sail.zeros' 14) (va_vpn va) (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage) sent
    (tlb_pte e) Hpriv Haccess Hsse Hpbmt Hpte Hshape Hleaf Hdeny)
    as (fault & tfault & Hfault & Hhit & Hhit_trace).
  pose proof (sail_translate_sv39_from_tlb_hit _ _ _ _
    (Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs))) _ _ _ _ _ _ _ _ _ _ _ _
    Htlb_lookup Hhit) as Htranslate.
  assert (Hbuild : Sail.build_exception_context (ST.Virtaddr va) (Sail.zeros' 64)
      access fault ST.S_Stage = ST.returnM ctx).
  { rewrite Hfault. exact (scalar_atomic_cached_page_fault_context va vm_access access _ Haccess). }
  destruct (sail_sv39_translateAddr_atomic_fault_from_translate cs eff base size va s ram access priv
    fault ctx _ Hactive Hcanon Hpriv (R_hart_satp h s Hrel)
    (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)) Hmisa Hsxl Huser vm_access Haccess
    Htranslate Hbuild) as (trace & Hrun & Htrace).
  exists trace. split.
  - exact (pte_read_run_embeds_into_scalar_board bcfg rom _ _ _ _ _ _ Hrun).
  - now rewrite Htrace, ptw_read_txns_app, Hlookup_trace, Hhit_trace.
Qed.

Theorem scalar_source_atomic_translation_fault `{FloatOps}
    cfg irqs mtime h ins aw rs1 access lrsc fetch_bus len raw tlb ic :
  let va := read_xreg h rs1 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let exc := page_fault_exc access in
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  fetch_instr_direct cfg h fetch_bus (FetchOk len raw (Some ins) tlb ic) ->
  hart_sbuf h = [] ->
  scalar_atomic_source_access ins aw rs1 access lrsc ->
  is_aligned va (atomic_width_to_access aw) = true ->
  translate_addr_direct cfg cs tlb priv access va [] (TransFault exc) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HTrap false (exception_code exc) va, HBus fetch_bus)
    (apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code exc) va).
Proof.
  intros va cs priv exc Hwait Hnone Hfetch Hbuffer Hshape Halign Htranslate.
  replace fetch_bus with (fetch_bus ++ []) by apply app_nil_r.
  refine (@StepUsing_AtomicTransOrProtFault H translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h fetch_bus [] len raw tlb ic
    ins aw rs1 access lrsc exc tlb Hwait Hnone Hfetch Hbuffer _ Halign _).
  - destruct ins; cbn [scalar_atomic_source_access] in Hshape; try contradiction;
      destruct Hshape as [<- [<- [<- <-]]].
    + left. now repeat eexists.
    + right. left. now repeat eexists.
    + right. right. now repeat eexists.
  - left. split; [exact Htranslate | reflexivity].
Qed.

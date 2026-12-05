From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  Sv39EquivPteRead Sv39EquivWalkRun Sv39EquivWalkBody Sv39EquivPteBusFault
  Sv39EquivPtePma Sv39EquivPtePmp Sv39EquivProtectedPte
  Sv39Equiv Sv39EquivCanonical Sv39EquivTranslateFault Sv39TranslateWrapper.

Import ListNotations Sv39Equiv Sv39EquivPteRead Sv39EquivWalkRun.
Open Scope Z_scope.

(** At this offset RocqVM's CLINT takes its default-zero arm. Sail's
    built-in MMIO path yields a guest load access fault at hart zero. *)
Theorem sv39_clint_hole_device_disagrees base size num_harts clint s ram :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  clint_read_reg num_harts clint 8 W8 = Some (Z_to_bv 64 0) /\
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.mmio_read (ST.Load ST.PageTableEntry) (ST.Physaddr (Z_to_bv 64 0x02000008)) 8)
      (s, ram) (Values.Err (ST.Physaddr (Z_to_bv 64 0x02000008), ST.E_Load_Access_Fault tt))
      (s, ram) tr /\ ptw_read_txns base size tr = [].
Proof.
  intro Hhart. split.
  - reflexivity.
  - exact (sail_clint_pte_mmio_access_fault base size s ram Hhart).
Qed.

Lemma qemu_virt_clint_hole_pte_route num_harts ram_size master sys :
  bus_route_step (qemu_virt_config num_harts ram_size) master
    (BusLoad (Z_to_bv 64 0x02000008) W8 RPTW) sys (BusOk (Z_to_bv 64 0)) sys.
Proof.
  destruct sys as [harts rom ram clint plic uart blk sig].
  eapply Route_CLINT; [reflexivity |].
  apply Clint_Load; reflexivity.
Qed.

Lemma qemu_virt_clint_hole_pte_no_busfault num_harts ram_size master sys sys' :
  ~ bus_route_step (qemu_virt_config num_harts ram_size) master
    (BusLoad (Z_to_bv 64 0x02000008) W8 RPTW) sys BusFault sys'.
Proof.
  intro Hroute. inversion Hroute; subst; try discriminate.
  match goal with
  | Hclint : clint_profile_step _ ?base ?size ?count ?req ?st BusFault ?st' |- _ =>
      change (clint_bus_step base size count req st BusFault st') in Hclint;
      inversion Hclint; subst; cbn beta iota zeta in *
  end.
  match goal with
  | Hfault : _ \/ _ |- _ => destruct Hfault; discriminate
  end.
Qed.

Lemma qemu_virt_clint_hole_rejects_pte_pma num_harts ram_size hid :
  pma_check_access (board_to_platform_cfg (qemu_virt_config num_harts ram_size) hid)
    (Z_to_bv 64 0x02000008) W8 AccLoad false true = None.
Proof. reflexivity. Qed.

(** With related PMA tables, QEMU virt's CLINT PTE denial occurs at
    protection on both sides, before the device read above. *)
Theorem sv39_clint_hole_pma_denies base size num_harts ram_size hid s ram :
  let cfg := board_to_platform_cfg (qemu_virt_config num_harts ram_size) hid in
  let pa := Z_to_bv 64 0x02000008 in
  R_pte_pma_regions cfg s ->
  pma_check_access cfg pa W8 AccLoad false true = None /\
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.pmaCheck (ST.Physaddr pa) 8 (ST.Load ST.PageTableEntry) ST.PBMT_PMA false)
      (s, ram) (Values.Err (ST.E_Load_Access_Fault tt)) (s, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intros cfg pa Hregions.
  assert (Hdeny : pma_check_access cfg pa W8 AccLoad false true = None)
    by exact (qemu_virt_clint_hole_rejects_pte_pma num_harts ram_size hid).
  split; [exact Hdeny |].
  destruct (sail_pma_check_pte cfg base size s ram pa Hregions
    ltac:(reflexivity) ltac:(reflexivity) ltac:(change (0x02000008 + 8 < 2 ^ 64); lia))
    as [tr [Hrun Htrace]].
  rewrite Hdeny in Hrun.
  exists tr. now split.
Qed.

Local Lemma sail_clint_hole_within_mmio base size s ram :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.within_mmio_readable (ST.Physaddr (Z_to_bv 64 0x02000008)) 8)
      (s, ram) true (s, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intro Hhart.
  unfold Sail.within_mmio_readable.
  change (Sail.get_config_rvfi tt) with false.
  unfold Sail.within_clint, ST.Defs.or_boolM.
  change (negb Sail.plat_have_clint) with false.
  cbn beta iota.
  eexists. split.
  - eapply SailRunNext; [reflexivity |].
    cbn beta zeta. rewrite Hhart. constructor.
  - reflexivity.
Qed.

(** Protection permits the W8 page-table read at the CLINT hole, where
    the generated device path returns a guest load access fault. *)
Theorem sail_clint_checked_pte_access_fault cfg cs base size s ram :
  let pa := Z_to_bv 64 0x02000008 in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_pte_pma_regions cfg s ->
  sv39_pte_pmp_profile (csr_pmp cs) s pa ->
  pmp_check (csr_pmp cs) PrivS pa W8 AccLoad = true ->
  pma_check_access cfg pa W8 AccLoad false true <> None ->
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.read_pte (ST.Physaddr pa) 8)
      (s, ram) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intros pa Hhart Hregions Hprofile Hallowed Hpma_allowed.
  assert (Hvalid : paddr_valid pa = true) by reflexivity.
  assert (Halign : Z.rem (bv_unsigned pa) 8 = 0) by reflexivity.
  assert (Hnowrap : bv_unsigned pa + 8 < 2 ^ 64) by reflexivity.
  destruct (sv39_pte_pmp_agrees base size (csr_pmp cs) s ram pa Hprofile Hnowrap)
    as [tpmp [Hpmp Htpmp]].
  rewrite Hallowed in Hpmp.
  destruct (sail_pma_check_pte cfg base size s ram pa Hregions Hvalid Halign Hnowrap)
    as [tpma [Hpma Htpma]].
  destruct (pma_check_access cfg pa W8 AccLoad false true) eqn:Hpma_access;
    [| contradiction].
  destruct (sail_pte_pma_priority_run base size pa s ram _ _ _ _ Hpma Hpmp Htpma Htpmp)
    as [tpriority [Hpriority Htpriority]].
  destruct (sail_clint_hole_within_mmio base size s ram Hhart)
    as [tmmio [Hmmio Htmmio]].
  destruct (sail_clint_pte_mmio_access_fault base size s ram Hhart)
    as [tread [Hread Htread]].
  exists (tpriority ++ tpmp ++ tmmio ++ tread). split.
  - eapply sail_read_pte_mmio_error; eassumption.
  - now rewrite !ptw_read_txns_app, Htpriority, Htpmp, Htmmio, Htread.
Qed.

(** Permitting PTE reads in CLINT exposes a walk-result difference at the
    root. The RocqVM transaction receives zero from the concrete router.
    The Sail walk receives a device error for the same W8 request. *)
Theorem sv39_clint_hole_root_walk_disagrees cfg cs base size num_harts ram_size master sys
    s ram vm_priv vm_access access priv mxr do_sum :
  let pa := Z_to_bv 64 0x02000008 in
  let va := Z_to_bv 64 0x40000000 in
  let table := Z_to_bv 44 0x2000 in
  let zero := Z_to_bv 64 0 in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = zero ->
  R_pte_pma_regions cfg s ->
  sv39_pte_pmp_profile (csr_pmp cs) s pa ->
  pmp_check (csr_pmp cs) PrivS pa W8 AccLoad = true ->
  pma_check_access cfg pa W8 AccLoad false true <> None ->
  bus_route_step (qemu_virt_config num_harts ram_size) master
    (BusLoad pa W8 RPTW) sys (BusOk zero) sys /\
  sv39_ptw cfg cs vm_priv vm_access va 2 (bv_unsigned table)
    [(BusLoad pa W8 RPTW, BusOk zero)] None (Some (page_fault_exc vm_access)) /\
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.pt_walk 39 (va_vpn va) access priv mxr do_sum table 2 false ST.S_Stage tt)
      (s, ram) (Values.Err (ST.PTW_No_Access tt, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intros pa va table zero Hhart Hregions Hprofile Hpmp Hpma.
  split; [apply qemu_virt_clint_hole_pte_route |]. split.
  - eapply PTW_InvalidPte; [exact Hpmp | exact Hpma | reflexivity].
  - destruct (sail_clint_checked_pte_access_fault cfg cs base size s ram
      Hhart Hregions Hprofile Hpmp Hpma) as [tr [Hread Htrace]].
    exists tr. split; [|exact Htrace].
    unfold Sail.pt_walk.
    eapply (sail_sv39_rec_no_access_run base size va table 2 access priv mxr do_sum
      s ram _ tr); [lia | exact Hread].
Qed.

(** The concrete root difference propagates through the architectural
    translation entry points on a canonical Sv39 miss. *)
Theorem sv39_clint_hole_translation_disagrees cfg cs tlb base size num_harts ram_size master sys
    s ram vm_priv vm_access access priv :
  let pa := Z_to_bv 64 0x02000008 in
  let va := Z_to_bv 64 0x40000000 in
  let table := Z_to_bv 44 0x2000 in
  let zero := Z_to_bv 64 0 in
  let eff := effective_priv cs vm_priv vm_access in
  translation_active cs eff = true ->
  Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) = table ->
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
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = zero ->
  R_pte_pma_regions cfg s ->
  sv39_pte_pmp_profile (csr_pmp cs) s pa ->
  pmp_check (csr_pmp cs) PrivS pa W8 AccLoad = true ->
  pma_check_access cfg pa W8 AccLoad false true <> None ->
  bus_route_step (qemu_virt_config num_harts ram_size) master
    (BusLoad pa W8 RPTW) sys (BusOk zero) sys /\
  translate_addr cfg cs tlb vm_priv vm_access va [(BusLoad pa W8 RPTW, BusOk zero)]
    (TransFault (page_fault_exc vm_access)) /\
  exists tr context,
    sail_run (registers_and_pte_reads base size)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram)
      (Values.Err (context, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = [] /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code (access_fault_exc vm_access)) /\
    ST.ExceptionContext_excinfo context = va /\ ST.ExceptionContext_excinfo_is_gva context = false.
Proof.
  intros pa va table zero eff Hactive Htable Hpriv Haccess Hsatp Hstatus Hslot
    Hmisa Hsxl Huser Hhart Hregions Hprofile Hpmp Hpma.
  destruct (sv39_clint_hole_root_walk_disagrees cfg cs base size num_harts ram_size master sys
    s ram eff vm_access access priv (bv_bit (csr_mstatus cs) mstatus_MXR_bit)
    (bv_bit (csr_mstatus cs) mstatus_SUM_bit) Hhart Hregions Hprofile Hpmp Hpma)
    as [Hroute [Hvm [t_walk [Hwalk Hwalk_trace]]]].
  split; [exact Hroute |]. split.
  { apply Trans_PtwFault; [exact Hactive | reflexivity |].
    pose proof (sail_satp_ppn_eq (csr_satp cs)) as Hppn.
    unfold to_sail_word in Hppn. rewrite Htable in Hppn.
    now rewrite <- Hppn. }
  destruct (sail_sv39_mode_from_registers base size s ram cs eff priv Hpriv Hactive
    Hsatp Hmisa Hsxl) as [t_mode [Hmode Hmode_trace]].
  destruct (sail_sv39_svukte_unqualified base size s ram eff priv access Hpriv Huser)
    as [t_ukte [Hukte Hukte_trace]].
  destruct (s_stage_asid_run base size s ram cs Hsatp) as [t_asid [Hasid Hasid_trace]].
  destruct (s_stage_root_run base size s ram cs Hsatp) as [t_root [Hroot Hroot_trace]].
  rewrite Htable in Hroot.
  destruct (s_stage_mstatus_runs base size s ram cs Hstatus)
    as [t_mxr [t_sum [Hmxr [Hsum [Hmxr_trace Hsum_trace]]]]].
  destruct (s_stage_tlb_misses_run base size s ram (satp_asid (csr_satp cs))
    (Sail.zeros' 14) (va_vpn va) Hslot) as [t_lookup [Hlookup Hlookup_trace]].
  destruct (s_stage_miss_event_run base size s ram) as [t_event [Hevent Hevent_trace]].
  pose proof (sail_translate_tlb_miss_sv39_fault base size (satp_asid (csr_satp cs))
    (Sail.zeros' 14) table (va_vpn va) access priv _ _ s ram _ t_walk Hwalk) as Hmiss.
  pose proof (s_stage_translate_from_miss _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hlookup Hevent Hmiss) as Htranslate.
  assert (Hstage : sail_run (registers_and_pte_reads base size)
      (@Sail.translate_stage 64 39 va access priv ST.S_Stage) (s, ram)
      (Values.Err (ST.PTW_No_Access tt, tt)) (s, ram)
      (t_asid ++ [] ++ t_mxr ++ t_sum ++ t_root ++ t_lookup ++ t_event ++ t_walk)).
  { eapply sail_translate_stage_sv39_fault_from_translate;
      [reflexivity | exact Hasid | apply s_stage_vmid_run | exact Hmxr | exact Hsum |
       exact Hroot | exact Htranslate]. }
  destruct (sail_sv39_fault_exception_context va access vm_access (ST.PTW_No_Access tt)
    (Sail.zeros' 64) Haccess ltac:(auto)) as [context [Hbuild [Hcode [Hva Hgva]]]].
  eexists _, context. split.
  - eapply sail_translateAddr_s_stage_from_vs_stage; try eassumption.
    + eapply sail_translate_vs_stage_sv39_from_stage; [exact Hpriv | exact Hmode | exact Hstage].
    + exists context. split; [reflexivity |]. rewrite Hbuild. constructor.
  - split; [|exact (conj Hcode (conj Hva Hgva))].
    rewrite !ptw_read_txns_app. cbn [ptw_read_txns flat_map].
    now rewrite Hmode_trace, Hukte_trace, Hasid_trace, Hmxr_trace, Hsum_trace,
      Hroot_trace, Hlookup_trace, Hevent_trace, Hwalk_trace.
Qed.

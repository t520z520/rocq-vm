From Stdlib Require Import List String ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun Sv39Equiv
  Sv39EquivPteRead Sv39EquivWalkRun Sv39EquivWalkBody Sv39EquivCheckedPte
  Sv39EquivCanonical Sv39EquivTranslateFault Sv39EquivPteBusFault Sv39EquivPtwAbort
  Sv39EquivCheckedPteAbort Sv39EquivProtection Sv39EquivPtePmp Sv39EquivPtePma
  Sv39EquivProtectedPte MemComposition Sv39EquivAbortTrace.

Import ListNotations Sv39Equiv Sv39EquivWalkRun.
Open Scope Z_scope.

(** At the architectural entry points an allowed but failed root read
    accounts for the same attempted W8 transaction. RocqVM produces a
    guest access fault and the generated Sail program terminates. *)
Theorem sv39_translate_injected_root_abort cfg cs tlb vm_priv vm_access
    base size abort_at va s ram access priv info tpma tpmp tmmio :
  let eff := effective_priv cs vm_priv vm_access in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  let pa := sv39_walk_pte_address va 2 table in
  let pte_access := ST.Load ST.PageTableEntry in
  let addr := ST.Physaddr pa in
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
  pmp_check (csr_pmp cs) PrivS pa W8 AccLoad = true ->
  pma_check_access cfg pa W8 AccLoad false true <> None ->
  range_contains base size pa W8 = true ->
  abort_at pa = true ->
  sail_run (registers_and_pte_reads base size)
    (Sail.check_pma_with_pmp_priority pte_access ST.PBMT_PMA ST.Supervisor addr 8 false)
    (s, ram) (Values.Ok info) (s, ram) tpma ->
  ptw_read_txns base size tpma = [] ->
  sail_run (registers_and_pte_reads base size) (Sail.pmpCheck addr 8 pte_access ST.Supervisor)
    (s, ram) None (s, ram) tpmp ->
  ptw_read_txns base size tpmp = [] ->
  sail_run (registers_and_pte_reads base size) (Sail.within_mmio_readable addr 8)
    (s, ram) false (s, ram) tmmio ->
  ptw_read_txns base size tmmio = [] ->
  translate_addr cfg cs tlb vm_priv vm_access va [(BusLoad pa W8 RPTW, BusFault)]
    (TransFault (access_fault_exc vm_access)) /\
  exists prefix,
    pte_sail_failure (registers_and_pte_abort base size abort_at)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram) "exit"%string
      (prefix ++ [pte_abort_event pa]) /\
    ptw_read_txns base size prefix = [] /\
    pte_abort_event_txns base size (pte_abort_event pa) = [(BusLoad pa W8 RPTW, BusFault)].
Proof.
  intros eff table pa pte_access addr Hactive Hcanon Hpriv Haccess Hsatp Hstatus Hmiss
    Hmisa Hsxl Huser Hpmp_vm Hpma_vm Hrange Habort Hpma Htpma Hpmp Htpmp Hmmio Htmmio.
  split.
  { apply Trans_PtwFault; [exact Hactive | exact Hcanon |].
    pose proof (sail_satp_ppn_eq (csr_satp cs)) as Htable.
    unfold to_sail_word in Htable.
    rewrite <- Htable. now apply PTW_BusFault. }
  destruct (sv39_pte_address_properties va 2 table) as [_ [Halign _]].
  destruct (sail_read_pte_injected_ram_abort base size abort_at pa (s, ram) info tpma tpmp tmmio
    Halign Hrange Habort Hpma Htpma Hpmp Htpmp Hmmio Htmmio) as [Hread Hattempt].
  assert (Hpa : sail_pte_addr 2 va table = pa).
  { exact (sv39_walk_pte_address_eq va 2%nat table ltac:(lia)). }
  assert (Hchecked : pte_sail_failure (registers_and_pte_abort base size abort_at)
    (Sail.read_pte (ST.Physaddr (sail_pte_addr 2 va table)) 8) (s, ram) "exit"%string
    (tpma ++ tpmp ++ tmmio ++ [pte_abort_event pa])).
  { rewrite Hpa. exact Hread. }
  pose proof (sail_sv39_pt_walk_pte_abort (registers_and_pte_abort base size abort_at)
    va table 2 access priv (bv_bit (csr_mstatus cs) mstatus_MXR_bit)
    (bv_bit (csr_mstatus cs) mstatus_SUM_bit) (s, ram)
    (tpma ++ tpmp ++ tmmio ++ [pte_abort_event pa]) ltac:(lia)
    (registers_and_pte_abort_reject_extra base size abort_at)
    Hchecked) as Hwalk.
  destruct (sail_sv39_translateAddr_injected_abort_from_walk cs vm_priv vm_access
    base size abort_at va s ram access priv _ Hactive Hcanon Hpriv Haccess Hsatp Hstatus
    Hmiss Hmisa Hsxl Huser Hwalk) as [prefix [Hrun [Hprefix _]]].
  exists (prefix ++ tpma ++ tpmp ++ tmmio).
  split.
  - repeat rewrite <- List.app_assoc. exact Hrun.
  - split; [|exact Hattempt].
    now rewrite !ptw_read_txns_app, Hprefix, Htpma, Htpmp, Htmmio.
Qed.

Corollary sv39_translate_protected_root_abort cfg cs tlb vm_priv vm_access
    base size abort_at va s ram access priv :
  let eff := effective_priv cs vm_priv vm_access in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  let pa := sv39_walk_pte_address va 2 table in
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
  pmp_check (csr_pmp cs) PrivS pa W8 AccLoad = true ->
  pma_check_access cfg pa W8 AccLoad false true <> None ->
  R_pte_pma_regions cfg s ->
  sv39_pte_pmp_profile (csr_pmp cs) s pa ->
  sv39_pte_ram_placement base size s pa ->
  abort_at pa = true ->
  translate_addr cfg cs tlb vm_priv vm_access va [(BusLoad pa W8 RPTW, BusFault)]
    (TransFault (access_fault_exc vm_access)) /\
  exists prefix,
    pte_sail_failure (registers_and_pte_abort base size abort_at)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram) "exit"%string
      (prefix ++ [pte_abort_event pa]) /\
    ptw_read_txns base size prefix = [] /\
    pte_abort_event_txns base size (pte_abort_event pa) = [(BusLoad pa W8 RPTW, BusFault)].
Proof.
  intros eff table pa Hactive Hcanon Hpriv Haccess Hsatp Hstatus Hmiss Hmisa Hsxl Huser
    Hpmp_allow Hpma_allow Hregions Hprofile [Hrange Hhtif Hclint Hsig] Habort.
  destruct (sv39_pte_address_properties va 2 table) as [Hvalid [Halign Hnowrap]].
  destruct (sv39_pte_pmp_agrees base size (csr_pmp cs) s ram pa Hprofile Hnowrap)
    as [tpmp [Hpmp Htpmp]].
  rewrite Hpmp_allow in Hpmp.
  destruct (sail_pma_check_pte cfg base size s ram pa Hregions Hvalid Halign Hnowrap)
    as [tpma [Hpma Htpma]].
  destruct (pma_check_access cfg pa W8 AccLoad false true) eqn:Hattrs; [|contradiction].
  destruct (sail_pte_pma_priority_run base size pa s ram _ _ _ _ Hpma Hpmp Htpma Htpmp)
    as [tpriority [Hpriority Htpriority]].
  destruct (sail_within_mmio_readable_non_mmio_width base size s ram pa 8
    ltac:(lia) Hhtif Hclint Hsig) as [tmmio Hmmio].
  apply plain_read_run_no_pte in Hmmio as [Hmmio Htmmio].
  eapply sv39_translate_injected_root_abort; try eassumption.
  change (pma_check_access cfg pa W8 AccLoad false true <> None).
  rewrite Hattrs. discriminate.
Qed.

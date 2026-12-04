From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamReadAdapter
  Sv39EquivPteRead Sv39EquivWalkRun Sv39EquivWalkBody Sv39EquivCheckedPte
  Sv39EquivProtectedPte Sv39EquivPtePma Sv39EquivPtePmp Sv39EquivTranslateFault
  MemComposition.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

(** The RAM placement conditions required only after protection allows the read. *)
Record sv39_pte_ram_placement base size (s : ST.regstate) (pa : paddr) : Prop := {
  pte_placement_range : range_contains base size pa W8 = true;
  pte_placement_no_htif : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None;
  pte_placement_no_clint : bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned pa + 8;
  pte_placement_no_sig : bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned pa + 8
}.

Definition sv39_pte_protection_denied cfg cs pa : Prop :=
  pmp_check (csr_pmp cs) PrivS pa W8 AccLoad = false \/
  pma_check_access cfg pa W8 AccLoad false true = None.

(** A successful checked RAM read with related PMP and PMA configurations. *)
Theorem sv39_paired_pte_read_protected cfg cs base size va s ram level table :
  let pa := sv39_walk_pte_address va level table in
  R_pte_pma_regions cfg s ->
  sv39_pte_pmp_profile (csr_pmp cs) s pa ->
  sv39_pte_ram_placement base size s pa ->
  pmp_check (csr_pmp cs) PrivS pa W8 AccLoad = true ->
  pma_check_access cfg pa W8 AccLoad false true <> None ->
  sv39_paired_pte_read cfg cs base size va s ram level table (pte_read_payload ram pa).
Proof.
  intros pa Hregions Hprofile [Hrange Hhtif Hclint Hsig] Hpmp_allow Hpma_allow.
  destruct (sv39_pte_address_properties va level table) as [Hvalid [Halign Hnowrap]].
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
  constructor.
  - exact Hpmp_allow.
  - change (pma_check_access cfg pa W8 AccLoad false true <> None).
    rewrite Hattrs. discriminate.
  - exists (tpriority ++ tpmp ++ tmmio ++ [pte_read_event ram pa]). split.
    + eapply sail_read_pte_exact; try eassumption.
      now apply sail_split_misaligned_aligned8.
    + now rewrite !ptw_read_txns_app, Htpriority, Htpmp, Htmmio, ptw_read_txns_single.
Qed.

(** Protection denial has no RAM-range or MMIO-exclusion premise. *)
Theorem sail_sv39_read_pte_protection_denied cfg cs base size va s ram level table :
  let pa := sv39_walk_pte_address va level table in
  R_pte_pma_regions cfg s ->
  sv39_pte_pmp_profile (csr_pmp cs) s pa ->
  sv39_pte_protection_denied cfg cs pa ->
  exists tr,
    sail_run (registers_and_pte_reads base size) (Sail.read_pte (ST.Physaddr pa) 8)
      (s, ram) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intros pa Hregions Hprofile Hdenied.
  destruct (sv39_pte_address_properties va level table) as [Hvalid [Halign Hnowrap]].
  destruct (sv39_pte_pmp_agrees base size (csr_pmp cs) s ram pa Hprofile Hnowrap)
    as [tpmp [Hpmp Htpmp]].
  destruct (sail_pma_check_pte cfg base size s ram pa Hregions Hvalid Halign Hnowrap)
    as [tpma [Hpma Htpma]].
  destruct (sail_pte_pma_priority_run base size pa s ram _ _ _ _ Hpma Hpmp Htpma Htpmp)
    as [tpriority [Hpriority Htpriority]].
  unfold sv39_pte_protection_denied in Hdenied.
  destruct (pma_check_access cfg pa W8 AccLoad false true);
    destruct (pmp_check (csr_pmp cs) PrivS pa W8 AccLoad).
  - destruct Hdenied; discriminate.
  - exists (tpriority ++ tpmp). split.
    + eapply sail_read_pte_pmp_denied; eassumption.
    + now rewrite ptw_read_txns_app, Htpriority, Htpmp.
  - exists tpriority. split; [now apply sail_read_pte_pma_denied | exact Htpriority].
  - exists tpriority. split; [now apply sail_read_pte_pma_denied | exact Htpriority].
Qed.

(** The successful reads of nonleaf PTEs are kept in the trace, even
    when protection blocks the final PTE before it issues a request. *)
Inductive sv39_protection_fault_reads cfg cs base size va s ram :
    nat -> mword 44 -> list BusTxn -> Prop :=
| Sv39ProtectionFaultEnd level table :
    let pa := sv39_walk_pte_address va level table in
    sv39_pte_pmp_profile (csr_pmp cs) s pa ->
    sv39_pte_protection_denied cfg cs pa ->
    sv39_protection_fault_reads cfg cs base size va s ram level table []
| Sv39ProtectionFaultNext level table rest :
    let pa := sv39_walk_pte_address va (S level) table in
    let pte := pte_read_payload ram pa in
    sv39_pte_pmp_profile (csr_pmp cs) s pa ->
    sv39_pte_ram_placement base size s pa ->
    pmp_check (csr_pmp cs) PrivS pa W8 AccLoad = true ->
    pma_check_access cfg pa W8 AccLoad false true <> None ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = false ->
    pte_A pte = false -> pte_D pte = false -> pte_U pte = false ->
    sv39_protection_fault_reads cfg cs base size va s ram level (sail_sv39_next_table pte) rest ->
    sv39_protection_fault_reads cfg cs base size va s ram (S level) table
      ((BusLoad (sv39_walk_pte_address va (S level) table) W8 RPTW, BusOk pte) :: rest).

Lemma sv39_protection_fault_walk_reads cfg cs base size va s ram level table txns :
  R_pte_pma_regions cfg s ->
  sv39_protection_fault_reads cfg cs base size va s ram level table txns ->
  sv39_fault_walk_reads cfg cs base size va s ram level table txns (ST.PTW_No_Access tt).
Proof.
  intros Hregions Hpath.
  induction Hpath as [level table pa Hpmp Hdeny
    |level table rest pa pte Hprofile Hplacement Hpmp Hpma Hshape Hleaf HA HD HU Htail IH].
  - destruct (sail_sv39_read_pte_protection_denied cfg cs base size va s ram level table
      Hregions Hpmp Hdeny) as [tr [Hrun Htrace]].
    eapply Sv39FaultReadsNoAccess; eassumption.
  - pose proof (sv39_paired_pte_read_protected cfg cs base size va s ram (S level) table
      Hregions Hprofile Hplacement Hpmp Hpma) as Hread.
    now apply Sv39FaultReadsNext.
Qed.

Theorem sv39_translate_protection_fault_agrees cfg cs tlb vm_priv vm_access
    base size va s ram access priv txns :
  let eff := effective_priv cs vm_priv vm_access in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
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
  R_pte_pma_regions cfg s ->
  sv39_protection_fault_reads cfg cs base size va s ram 2 table txns ->
  translate_addr cfg cs tlb vm_priv vm_access va txns (TransFault (access_fault_exc vm_access)) /\
  exists tr context,
    sail_run (registers_and_pte_reads base size)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram)
      (Values.Err (context, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = txns /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code (access_fault_exc vm_access)) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false.
Proof.
  intros eff table Hactive Hcanon Hpriv Haccess Hsatp Hstatus Hmiss Hmisa Hsxl Huser
    Hsse Hpbmt Hregions Hpath.
  pose proof (sv39_protection_fault_walk_reads _ _ _ _ _ _ _ _ _ _ Hregions Hpath) as Hfault.
  change (access_fault_exc vm_access) with (sv39_walk_exception vm_access (ST.PTW_No_Access tt)).
  eapply sv39_translate_canonical_fault_agrees_on_miss; try eassumption.
  now constructor.
Qed.

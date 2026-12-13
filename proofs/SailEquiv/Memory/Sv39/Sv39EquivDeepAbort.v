From Stdlib Require Import List String ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From Riscv Require Import sail_riscv_types.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun Sv39Equiv
  Sv39EquivValidity Sv39EquivValidityRun Sv39EquivPteRead Sv39EquivWalkRun Sv39EquivWalkBody
  Sv39EquivPteBusFault Sv39EquivCheckedPteAbort Sv39EquivPtwAbort
  Sv39EquivNonleafAbort Sv39EquivAbortTrace Sv39EquivProtection
  Sv39EquivPtePma Sv39EquivPtePmp Sv39EquivTranslateFault.

Import ListNotations Sv39Equiv Sv39EquivValidity Sv39EquivValidityRun Sv39EquivWalkRun.
Open Scope Z_scope.
Open Scope list_scope.

(** The address-selected fault is the last operation of a checked walk.
    Every earlier read follows a valid nonleaf and is outside the fault
    selector. Thus aliased PTE reads follow the actual injection policy. *)
Inductive sv39_injected_abort_walk_reads cfg cs base size abort_at va s ram :
    nat -> mword 44 -> list BusTxn -> Prop :=
| Sv39InjectedAbortHere level table :
    let pa := sv39_walk_pte_address va level table in
    sv39_pte_pmp_profile (csr_pmp cs) s pa ->
    sv39_pte_ram_placement base size s pa ->
    pmp_check (csr_pmp cs) PrivS pa W8 AccLoad = true ->
    pma_check_access cfg pa W8 AccLoad false true <> None ->
    abort_at pa = true ->
    sv39_injected_abort_walk_reads cfg cs base size abort_at va s ram level table
      [(BusLoad pa W8 RPTW, BusFault)]
| Sv39InjectedAbortNext level table pte rest :
    let pa := sv39_walk_pte_address va (S level) table in
    sv39_paired_pte_read cfg cs base size va s ram (S level) table pte ->
    abort_at pa = false ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = false ->
    pte_A pte = false -> pte_D pte = false -> pte_U pte = false ->
    sv39_injected_abort_walk_reads cfg cs base size abort_at va s ram level
      (sail_sv39_next_table pte) rest ->
    sv39_injected_abort_walk_reads cfg cs base size abort_at va s ram (S level) table
      ((BusLoad pa W8 RPTW, BusOk pte) :: rest).

(** A protected RAM read supplies the completed nonleaf prefix directly
    from the shared RAM contents and the protection profiles. *)
Lemma sv39_injected_abort_next_from_protection cfg cs base size abort_at va s ram level table rest :
  let pa := sv39_walk_pte_address va (S level) table in
  let pte := pte_read_payload ram pa in
  R_pte_pma_regions cfg s ->
  sv39_pte_pmp_profile (csr_pmp cs) s pa ->
  sv39_pte_ram_placement base size s pa ->
  pmp_check (csr_pmp cs) PrivS pa W8 AccLoad = true ->
  pma_check_access cfg pa W8 AccLoad false true <> None ->
  abort_at pa = false ->
  pte_is_valid_shape pte = true ->
  pte_is_leaf pte = false ->
  pte_A pte = false -> pte_D pte = false -> pte_U pte = false ->
  sv39_injected_abort_walk_reads cfg cs base size abort_at va s ram level
    (sail_sv39_next_table pte) rest ->
  sv39_injected_abort_walk_reads cfg cs base size abort_at va s ram (S level) table
    ((BusLoad pa W8 RPTW, BusOk pte) :: rest).
Proof.
  intros pa pte Hregions Hpmp Hplacement Hallowed Hpma Hkeep Hshape Hleaf HA HD HU Htail.
  apply Sv39InjectedAbortNext; try assumption.
  now apply sv39_paired_pte_read_protected.
Qed.

(** A walk-level certificate contains one final fault. Each earlier
    transaction is a completed PTE read at a strictly higher level. *)
Lemma sv39_injected_abort_walk_trace_shape cfg cs base size abort_at va s ram level table txns :
  sv39_injected_abort_walk_reads cfg cs base size abort_at va s ram level table txns ->
  exists completed pa,
    txns = completed ++ [(BusLoad pa W8 RPTW, BusFault)] /\
    (List.length completed <= level)%nat /\
    Forall (fun txn => exists addr pte, txn = (BusLoad addr W8 RPTW, BusOk pte)) completed.
Proof.
  induction 1 as [level table pa Hprofile Hplacement Hpmp Hpma Habort
    |level table pte rest pa Hpaired Hkeep Hshape Hleaf HA HD HU Htail
      [completed [failed [Htxns [Hlength Hread]]]]].
  - exists [], pa. split; [reflexivity |]. split; [cbn; lia | constructor].
  - exists ((BusLoad pa W8 RPTW, BusOk pte) :: completed), failed.
    split; [now rewrite Htxns |]. split; [cbn; lia |].
    constructor; [now exists pa, pte | exact Hread].
Qed.

Theorem sv39_injected_abort_rec_walk_agrees cfg cs vm_priv vm_access base size
    abort_at va s ram level table txns access priv mxr do_sum :
  (level < 3)%nat ->
  R_pte_pma_regions cfg s ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  sv39_injected_abort_walk_reads cfg cs base size abort_at va s ram level table txns ->
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table) txns
    None (Some (access_fault_exc vm_access)) /\
  exists tr,
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
      pte_sail_failure (registers_and_pte_abort base size abort_at)
        (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv mxr do_sum
          table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
        (s, ram) "exit"%string tr) /\
    ptw_abort_txns base size tr = txns.
Proof.
  intros Hlevel Hregions Hsse Hpbmt Hpath.
  pose (handle := registers_and_pte_abort base size abort_at).
  assert (Hextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { apply registers_and_pte_abort_reject_extra. }
  induction Hpath as
    [level table pa Hprofile Hplacement Hpmp Hpma Habort
    |level table pte rest pa Hpaired Hkeep Hshape Hleaf HA HD HU Htail IH].
  - split; [now apply PTW_BusFault |].
    destruct (sail_sv39_protected_abort_read cfg cs base size abort_at va s ram level table
      Hregions Hprofile Hplacement Hpmp Hpma Habort) as [tr [Hread Htrace]].
    exists tr. split; [|exact Htrace].
    rewrite <- (sv39_walk_pte_address_eq va level table Hlevel) in Hread.
    now apply sail_sv39_rec_pte_abort.
  - destruct Hpaired as [Hpmp Hpma [tread [Hread Htread]]].
    destruct (IH ltac:(lia)) as [Hvm [tnext [Hnext Htnext]]].
    split.
    { rewrite sail_sv39_next_table_unsigned in Hvm. now apply PTW_NonLeafStep. }
    assert (Hvalid : vm_pte_valid pte = true).
    { unfold vm_pte_valid. now rewrite Hshape, Hleaf, HA, HD, HU. }
    assert (Hnonleaf : Sail.pte_is_non_leaf (flags_of pte) = true).
    { unfold flags_of. rewrite pte_leaf_eq in Hleaf by exact Hshape.
      now apply Bool.negb_false_iff in Hleaf. }
    destruct (s_stage_validity_run base size s ram pte Hsse Hpbmt) as [tvalid [Hguard Htvalid]].
    rewrite Hvalid in Hguard.
    pose proof (registers_and_pte_abort_lift_no_pte_reads base size abort_at _ _ _ _ _ _
      Hguard Htvalid) as Hguard'.
    assert (Hread' : sail_run handle
      (Sail.read_pte (ST.Physaddr (sail_pte_addr (Z.of_nat (S level)) va table)) 8)
      (s, ram) (Values.Ok pte) (s, ram) tread).
    { rewrite (sv39_walk_pte_address_eq va (S level) table Hlevel).
      eapply registers_and_pte_abort_lift_on_read_trace; [exact Hread |].
      intros p w k word Htxn. rewrite Htread in Htxn.
      destruct Htxn as [Heq | []]. injection Heq as <-. exact Hkeep. }
    exists (tread ++ tvalid ++ tnext). split.
    + eapply sail_sv39_rec_nonleaf_abort; try eassumption. lia.
    + rewrite !ptw_abort_txns_app.
      rewrite (ptw_abort_txns_completed _ _ _ _ _ _ _ _ Hread),
        (ptw_abort_txns_completed _ _ _ _ _ _ _ _ Hguard).
      now rewrite Htread, Htvalid, Htnext.
Qed.

(** At any of the three page-table levels the observable transcript
    retains preceding completed reads and the failed attempt. *)
Theorem sv39_translate_injected_abort_walk_agrees cfg cs tlb vm_priv vm_access
    base size abort_at va s ram access priv txns :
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
  R_pte_pma_regions cfg s ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  sv39_injected_abort_walk_reads cfg cs base size abort_at va s ram 2 table txns ->
  translate_addr cfg cs tlb vm_priv vm_access va txns (TransFault (access_fault_exc vm_access)) /\
  exists tr, pte_sail_failure (registers_and_pte_abort base size abort_at)
    (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram) "exit"%string tr /\
    ptw_abort_txns base size tr = txns.
Proof.
  intros eff table Hactive Hcanon Hpriv Haccess Hsatp Hstatus Hmiss Hmisa Hsxl Huser
    Hregions Hsse Hpbmt Hpath.
  destruct (sv39_injected_abort_rec_walk_agrees cfg cs eff vm_access base size abort_at
    va s ram 2 table txns access priv (bv_bit (csr_mstatus cs) mstatus_MXR_bit)
    (bv_bit (csr_mstatus cs) mstatus_SUM_bit) ltac:(lia) Hregions Hsse Hpbmt Hpath)
    as [Hvm [tr [Hwalk Htrace]]].
  split.
  { apply Trans_PtwFault; [exact Hactive | exact Hcanon |].
    pose proof (sail_satp_ppn_eq (csr_satp cs)) as Htable.
    unfold to_sail_word in Htable. now rewrite <- Htable. }
  specialize (Hwalk false (ST.Defs.Zwf_guarded 2)).
  destruct (sail_sv39_translateAddr_injected_abort_from_walk cs vm_priv vm_access base size
    abort_at va s ram access priv tr Hactive Hcanon Hpriv Haccess Hsatp Hstatus Hmiss
    Hmisa Hsxl Huser Hwalk) as [prefix [Hrun [_ Hprefix]]].
  exists (prefix ++ tr). split; [exact Hrun |].
  now rewrite ptw_abort_txns_app, Hprefix, Htrace.
Qed.

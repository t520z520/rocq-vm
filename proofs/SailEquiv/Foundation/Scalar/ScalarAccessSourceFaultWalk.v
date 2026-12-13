(** * Deriving checked fault paths from the source walk *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge
  Sv39EquivValidity Sv39EquivPteRead Sv39EquivWalkRun Sv39EquivWalkBody Sv39EquivTranslateFault Sv39EquivAdFault
  ScalarAccessSourceWalk ScalarAccessSourceRamTrace.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

Definition scalar_pte_denials_paired cfg cs base size va s ram : Prop :=
  forall level table,
    let pa := sv39_walk_pte_address va level table in
    (pmp_check (csr_pmp cs) PrivS pa W8 AccLoad = false \/
     pma_check_access cfg pa W8 AccLoad false true = None) ->
    exists fault tr,
      SailRun.sail_run (registers_and_pte_reads base size)
        (Sail.read_pte (ST.Physaddr pa) 8)
        (s, ram) (Values.Err fault) (s, ram) tr /\ ptw_read_txns base size tr = [].

(** A witness for the aligned leaf case, where both models distinguish
    ordinary permission denial from a missing accessed/dirty bit. *)
Definition scalar_leaf_faults_classified cfg cs eff acc base size va s ram access priv : Prop :=
  forall level table pte,
    let txns := [(BusLoad (sv39_walk_pte_address va level table) W8 RPTW, BusOk pte)] in
    sv39_paired_pte_read cfg cs base size va s ram level table pte ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = true ->
    pte_superpage_aligned (level_of_nat level) pte = true ->
    pte_check_perm cs eff acc pte = false ->
    sv39_permission_fault_reads cfg cs eff acc base size va s ram level table txns \/
    sv39_ad_fault_walk_reads cfg cs acc access priv base size va s ram level table txns pte.

Lemma scalar_leaf_faults_classified_from_permissions cfg cs eff acc base size va s ram access priv :
  sv39_permission_priv eff priv ->
  sv39_permission_access acc access ->
  scalar_leaf_faults_classified cfg cs eff acc base size va s ram access priv.
Proof.
  intros Hpriv Haccess level table pte txns Hread Hshape Hleaf Halign Hdeny.
  destruct (pte_check_perm cs eff acc (sv39_pte_with_ad pte)) eqn:Hallow.
  - right. eapply sv39_ad_fault_reads_leaf_from_permission; try eassumption.
    eapply sv39_permission_with_ad_only; try eassumption.
    now inversion Haccess.
  - left. apply Sv39PermissionFaultLeaf; try assumption.
    intros other_access other_priv Hother_priv Hother_access.
    now rewrite (sail_sv39_permission_eq_ignoring_ad cs other_priv eff other_access acc
      pte Hother_priv Hother_access Hshape), Hallow.
Qed.

Theorem scalar_source_fault_walk_is_checked cfg cs eff acc base size va s ram level table
    txns exc access priv :
  scalar_ram_pte_reads_paired cfg cs base size va s ram ->
  scalar_pte_denials_paired cfg cs base size va s ram ->
  scalar_leaf_faults_classified cfg cs eff acc base size va s ram access priv ->
  sv39_ptw cfg cs eff acc va level (bv_unsigned table) txns None (Some exc) ->
  Forall scalar_ram_load_store_success txns ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  (exists fault, sv39_fault_walk_reads cfg cs base size va s ram level table txns fault /\
    sv39_walk_exception acc fault = exc) \/
  (exc = page_fault_exc acc /\ sv39_permission_fault_reads cfg cs eff acc base size va s ram level table txns) \/
  (exc = page_fault_exc acc /\ exists pte,
    sv39_ad_fault_walk_reads cfg cs acc access priv base size va s ram level table txns pte).
Proof.
  intros Hpair Hdenials Hleaf_fault Hwalk.
  remember (bv_unsigned table) as root eqn:Hroot.
  remember (@None (Sv39Level * word64)) as leaf eqn:Hleaf.
  remember (Some exc) as fault eqn:Hfault.
  revert table Hroot.
  induction Hwalk; intros root_table Hroot Hsuccess Hbus; try discriminate;
    subst table_ppn; try (injection Hfault as <-).
  - destruct (Hdenials lvl root_table H) as (denial & trace & Hrun & Hempty).
    left. exists (ST.PTW_No_Access tt). split; [econstructor; eassumption|reflexivity].
  - inversion Hsuccess as [|tx rest Hhead Hrest]; subst tx rest.
    destruct Hhead as (_ & result & Hvalue). discriminate.
  - destruct (ScalarAccessSourceWalk.scalar_ram_ptw_head_and_tail _ _ _ _ _ _ Hbus) as [Hread _].
    left. exists (ST.PTW_Invalid_PTE tt). split; [|reflexivity].
    apply Sv39InvalidReadsEnd; [apply Hpair; assumption|assumption].
  - destruct (ScalarAccessSourceWalk.scalar_ram_ptw_head_and_tail _ _ _ _ _ _ Hbus) as [Hread _].
    pose proof (Hpair lvl root_table pte H H0 Hread) as Hpaired.
    destruct H3 as [Halign | Hperm].
    + left. exists (ST.PTW_Misaligned tt). split; [|reflexivity].
      apply Sv39FaultReadsMisaligned; try assumption. destruct lvl; simpl in Halign; try discriminate; lia.
    + destruct (pte_superpage_aligned (level_of_nat lvl) pte) eqn:Halign.
      * destruct (Hleaf_fault lvl root_table pte Hpaired H1 H2 Halign Hperm) as [Hperm_path|Had_path].
        -- right. left. now split.
        -- right. right. split; [reflexivity|now exists pte].
      * left. exists (ST.PTW_Misaligned tt). split; [|reflexivity].
        apply Sv39FaultReadsMisaligned; try assumption. destruct lvl; simpl in Halign; try discriminate; lia.
  - destruct (ScalarAccessSourceWalk.scalar_ram_ptw_head_and_tail _ _ _ _ _ _ Hbus) as [Hread _].
    left. exists (ST.PTW_Invalid_PTE tt). split; [|reflexivity].
    apply Sv39InvalidReadsNonLeafAtZero; try assumption. apply Hpair; assumption.
  - inversion Hsuccess as [|tx rest_txn Hhead Hrest]; subst tx rest_txn.
    destruct (ScalarAccessSourceWalk.scalar_ram_ptw_head_and_tail _ _ _ _ _ _ Hbus) as [Hread Htail].
    pose proof (Hpair (S lvl') root_table pte H H0 Hread) as Hpaired.
    assert (Hnext : pte_ppn pte = bv_unsigned (sail_sv39_next_table pte)).
    { symmetry. apply sail_sv39_next_table_unsigned. }
    destruct (IHHwalk Hleaf Hfault (sail_sv39_next_table pte) Hnext Hrest Htail)
      as [(walk_fault & Hchecked & Hcause)|[(Hcause & Hchecked)|(Hcause & terminal & Hchecked)]].
    + left. exists walk_fault. split; [now apply Sv39FaultReadsNext|exact Hcause].
    + right. left. split; [exact Hcause|now apply Sv39PermissionFaultNext].
    + right. right. split; [exact Hcause|]. exists terminal. now apply Sv39AdFaultReadsNext.
  - destruct (ScalarAccessSourceWalk.scalar_ram_ptw_head_and_tail _ _ _ _ _ _ Hbus) as [Hread _].
    left. exists (ST.PTW_Invalid_PTE tt). split; [|reflexivity].
    apply Sv39InvalidReadsReserved; try assumption. apply Hpair; assumption.
Qed.

Lemma scalar_source_checked_fault_at_root cfg cs eff acc base size va s ram table txns exc access priv :
  scalar_ram_pte_reads_paired cfg cs base size va s ram ->
  scalar_pte_denials_paired cfg cs base size va s ram ->
  scalar_leaf_faults_classified cfg cs eff acc base size va s ram access priv ->
  sv39_ptw cfg cs eff acc va 2 (bv_unsigned table) txns None (Some exc) ->
  Forall scalar_ram_load_store_success txns ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  exists fault, sv39_translate_fault_reads cfg cs eff acc base size va s ram access priv table txns fault /\
    sv39_walk_exception acc fault = exc.
Proof.
  intros Hpair Hdenial Hclassify Hwalk Hsuccess Hbus.
  destruct (scalar_source_fault_walk_is_checked cfg cs eff acc base size va s ram 2 table txns exc
    access priv Hpair Hdenial Hclassify Hwalk Hsuccess Hbus)
    as [(fault & Hfault & Hcause)|[(-> & Hfault)|(-> & pte & Hfault)]].
  - exists fault. split; [now apply Sv39TranslateWalkFault|exact Hcause].
  - exists (ST.PTW_No_Permission tt). split; [now apply Sv39TranslatePermissionFault|reflexivity].
  - exists (ST.PTW_PTE_Needs_Update tt). split; [now apply Sv39TranslateAdFault with (leaf := pte)|reflexivity].
Qed.

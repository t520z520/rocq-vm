(** * Deriving checked Sail walk premises from source paths and RAM reads *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge Sv39EquivWalkBody.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_ram_pte_reads_paired cfg cs base size va s ram : Prop :=
  forall level table pte,
    let pa := sv39_walk_pte_address va level table in
    pmp_check (csr_pmp cs) PrivS pa W8 AccLoad = true ->
    pma_check_access cfg pa W8 AccLoad false true <> None ->
    ram_bus_step base size (BusLoad pa W8 RPTW) ram (BusOk pte) ram ->
    sv39_paired_pte_read cfg cs base size va s ram level table pte.

Local Lemma scalar_ram_ptw_head_and_tail base size pa payload xs ram :
  bus_txns_step (ram_bus_step base size) ((BusLoad pa W8 RPTW, BusOk payload) :: xs) ram ram ->
  ram_bus_step base size (BusLoad pa W8 RPTW) ram (BusOk payload) ram /\
  bus_txns_step (ram_bus_step base size) xs ram ram.
Proof.
  inversion 1 as [|req resp rest mem middle after Hread Htail]; subst.
  pose proof (ram_load_pure base size pa W8 RPTW ram payload middle Hread) as Heq.
  subst middle. now split.
Qed.

Theorem scalar_source_success_walk_is_checked cfg cs eff acc base size va s ram level table
    txns leaf_level leaf_pte :
  scalar_ram_pte_reads_paired cfg cs base size va s ram ->
  sv39_ptw cfg cs eff acc va level (bv_unsigned table) txns (Some (leaf_level, leaf_pte)) None ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  exists depth, level_of_nat depth = leaf_level /\
    sv39_success_walk_reads cfg cs eff acc base size va s ram level table txns depth leaf_pte.
Proof.
  intros Hpair Hwalk.
  remember (bv_unsigned table) as root eqn:Hroot.
  remember (Some (leaf_level, leaf_pte)) as leaf eqn:Hleaf.
  remember (@None Exception) as fault eqn:Hfault.
  revert table Hroot.
  induction Hwalk; intros root_table Hroot Hbus; try discriminate.
  - injection Hleaf as <- <-.
    destruct (scalar_ram_ptw_head_and_tail _ _ _ _ _ _ Hbus) as [Hread _].
    subst table_ppn. exists lvl. split; [reflexivity|].
    apply Sv39SuccessReadsLeaf; try assumption. apply Hpair; assumption.
  - subst table_ppn.
    destruct (scalar_ram_ptw_head_and_tail _ _ _ _ _ _ Hbus) as [Hread Htail].
    assert (Hnext : pte_ppn pte = bv_unsigned (sail_sv39_next_table pte)).
    { symmetry. apply sail_sv39_next_table_unsigned. }
    destruct (IHHwalk Hleaf Hfault (sail_sv39_next_table pte) Hnext Htail)
      as (depth & Hleaf_level & Hchecked).
    exists depth. split; [exact Hleaf_level|].
    apply Sv39SuccessReadsNext; try assumption. apply Hpair; assumption.
Qed.

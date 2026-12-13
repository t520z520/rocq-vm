(** * Classifying source atomic page-table faults *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge
  Sv39Equiv Sv39EquivValidity Sv39EquivPteRead Sv39EquivWalkRun Sv39EquivWalkBody Sv39EquivTranslateFault Sv39EquivAdFault
  ScalarAccessSourceWalk ScalarAccessSourceRamTrace ScalarAccessSourceFaultWalk
  ScalarAccessAtomicLeafWalkFault ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect HartStateEquiv Sv39EquivPmpScan.
From RocqVM.Machine Require Import Virt.

Import ListNotations Sv39Equiv Sv39EquivWalkRun.
Open Scope Z_scope.

Theorem scalar_source_atomic_fault_walk_is_checked cfg cs eff acc base size va s ram level table
    txns exc :
  scalar_ram_pte_reads_paired cfg cs base size va s ram ->
  scalar_pte_denials_paired cfg cs base size va s ram ->
  sv39_ptw cfg cs eff acc va level (bv_unsigned table) txns None (Some exc) ->
  Forall scalar_ram_load_store_success txns ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  (exists fault, sv39_fault_walk_reads cfg cs base size va s ram level table txns fault /\
    sv39_walk_exception acc fault = exc) \/
  (exc = page_fault_exc acc /\ exists leaf,
    scalar_atomic_aligned_leaf_walk_reads cfg cs base size va s ram level table txns leaf /\
    pte_check_perm cs eff acc leaf = false).
Proof.
  intros Hpair Hdenials Hwalk.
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
      * right. split; [reflexivity|]. exists pte. split; [|exact Hperm].
        now apply ScalarAtomicAlignedLeaf.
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
      as [(walk_fault & Hchecked & Hcause)|(Hcause & terminal & Hchecked & Hperm)].
    + left. exists walk_fault. split; [now apply Sv39FaultReadsNext|exact Hcause].
    + right. split; [exact Hcause|]. exists terminal. split; [|exact Hperm].
      now apply ScalarAtomicAlignedLeafNext.
  - destruct (ScalarAccessSourceWalk.scalar_ram_ptw_head_and_tail _ _ _ _ _ _ Hbus) as [Hread _].
    left. exists (ST.PTW_Invalid_PTE tt). split; [|reflexivity].
    apply Sv39InvalidReadsReserved; try assumption. apply Hpair; assumption.
Qed.

Theorem scalar_exact_board_classify_atomic_walk_fault ram_size hid h s ram access va txns exc :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) access in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  scalar_exact_board_sv39_controls ram_size s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sv39_ptw cfg cs eff access va 2 (satp_ppn (csr_satp cs)) txns None (Some exc) ->
  Forall scalar_ram_load_store_success txns ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  (exists fault, sv39_fault_walk_reads cfg cs base size va s ram 2 table txns fault /\
    sv39_walk_exception access fault = exc) \/
  (exc = page_fault_exc access /\ exists leaf,
    scalar_atomic_aligned_leaf_walk_reads cfg cs base size va s ram 2 table txns leaf /\
    pte_check_perm cs eff access leaf = false).
Proof.
  intros board cfg base size cs eff table Hsize Hrel Hcontrols Hlegal Hwalk Hsuccess Hbus.
  destruct Hcontrols as [Hpma Hhtif _ _ _].
  pose proof (scalar_exact_board_pte_pma_regions ram_size hid s Hsize Hpma) as Hregions.
  pose proof (R_hart_pmp h s Hrel) as Hpmp.
  eapply scalar_source_atomic_fault_walk_is_checked; [| | |exact Hsuccess|exact Hbus].
  - exact (scalar_exact_board_ram_pte_reads_paired ram_size hid cs va s ram
      Hregions Hpmp Hlegal Hhtif).
  - exact (scalar_exact_board_pte_denials_paired ram_size hid cs va s ram Hregions Hpmp Hlegal).
  - assert (Hppn : bv_unsigned table = satp_ppn (csr_satp cs))
      by exact (sail_satp_ppn_eq (csr_satp cs)).
    now rewrite Hppn.
Qed.

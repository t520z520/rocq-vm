(** * Existence of direct source translations with executable RAM walks *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace
  ScalarAccessBoardSourceFaultDenial.

Import ListNotations.
Open Scope Z_scope.

Theorem sv39_walk_has_matching_ram_trace cfg cs eff access va base size ram :
  (forall pa, pma_check_access cfg pa W8 AccLoad false true <> None ->
    range_contains base size pa W8 = true) ->
  forall level table,
    exists txns,
      bus_txns_step (ram_bus_step base size) txns ram ram /\
      Forall scalar_ram_load_store_success txns /\
      ((exists leaf_level pte,
        sv39_ptw cfg cs eff access va level table txns (Some (leaf_level, pte)) None) \/
       (exists exc, sv39_ptw cfg cs eff access va level table txns None (Some exc))).
Proof.
  intro Hram. fix IH 1. intros level table.
  set (pa := Z_to_bv 64 (Z.shiftl table 12 + 8 * va_vpn_idx va level)).
  destruct (pmp_check (csr_pmp cs) PrivS pa W8 AccLoad) eqn:Hpmp.
  2: { exists []. split; [constructor|]. split; [constructor|].
       right. exists (access_fault_exc access). apply PTW_PmpPmaFault. now left. }
  destruct (pma_check_access cfg pa W8 AccLoad false true) as [attrs|] eqn:Hpma.
  2: { exists []. split; [constructor|]. split; [constructor|].
       right. exists (access_fault_exc access). apply PTW_PmpPmaFault. now right. }
  assert (Hpma_ok : pma_check_access cfg pa W8 AccLoad false true <> None)
    by (rewrite Hpma; discriminate).
  set (pte := le_bytes_to_word64 (mem_read_bytes ram pa 8)).
  set (req := BusLoad pa W8 RPTW).
  set (txn := (req, BusOk pte)).
  assert (Hread : ram_bus_step base size req ram (BusOk pte) ram).
  { unfold req, pte. apply Ram_Load, Hram, Hpma_ok. }
  assert (Hprefix : forall tail,
    bus_txns_step (ram_bus_step base size) tail ram ram ->
    Forall scalar_ram_load_store_success tail ->
    bus_txns_step (ram_bus_step base size) (txn :: tail) ram ram /\
    Forall scalar_ram_load_store_success (txn :: tail)).
  { intros tail Hbus Hsuccess. split.
    - econstructor; eassumption.
    - constructor; [split; [exact I|eexists; reflexivity]|exact Hsuccess]. }
  destruct (Hprefix [] (BusTxns_Nil _ ram) (Forall_nil scalar_ram_load_store_success)) as
    [Hsingle Hsuccess].
  destruct (pte_is_valid_shape pte) eqn:Hshape.
  2: { exists [txn]. split; [exact Hsingle|]. split; [exact Hsuccess|].
       right. exists (page_fault_exc access). now apply PTW_InvalidPte. }
  destruct (pte_is_leaf pte) eqn:Hleaf.
  - destruct (pte_superpage_aligned (level_of_nat level) pte) eqn:Halign.
    2: { exists [txn]. split; [exact Hsingle|]. split; [exact Hsuccess|].
         right. exists (page_fault_exc access). apply PTW_LeafFault; try assumption. now left. }
    destruct (pte_check_perm cs eff access pte) eqn:Hpermission.
    + exists [txn]. split; [exact Hsingle|]. split; [exact Hsuccess|].
      left. exists (level_of_nat level), pte. now apply PTW_LeafOk.
    + exists [txn]. split; [exact Hsingle|]. split; [exact Hsuccess|].
      right. exists (page_fault_exc access). apply PTW_LeafFault; try assumption. now right.
  - destruct level as [|lower].
    + exists [txn]. split; [exact Hsingle|]. split; [exact Hsuccess|].
      right. exists (page_fault_exc access). now apply PTW_NonLeafAt0.
    + destruct (pte_D pte) eqn:Hd, (pte_A pte) eqn:Ha, (pte_U pte) eqn:Hu;
        try solve [exists [txn]; split; [exact Hsingle|]; split; [exact Hsuccess|];
          right; exists (page_fault_exc access); apply PTW_NonLeafReservedBits;
          try assumption; auto].
      destruct (IH lower (pte_ppn pte)) as
        (tail & Htail_bus & Htail_ok & [(lv & leaf & Htail)|(exc & Htail)]).
      * destruct (Hprefix tail Htail_bus Htail_ok) as [Hbus Hsuccess'].
        exists (txn :: tail). split; [exact Hbus|]. split; [exact Hsuccess'|].
        left. exists lv, leaf. now apply PTW_NonLeafStep.
      * destruct (Hprefix tail Htail_bus Htail_ok) as [Hbus Hsuccess'].
        exists (txn :: tail). split; [exact Hbus|]. split; [exact Hsuccess'|].
        right. exists exc. now apply PTW_NonLeafStep.
Qed.

Theorem direct_translation_has_matching_ram_trace cfg cs tlb priv access va base size ram :
  (forall pa, pma_check_access cfg pa W8 AccLoad false true <> None ->
    range_contains base size pa W8 = true) ->
  exists txns result,
    translate_addr_direct cfg cs tlb priv access va txns result /\
    bus_txns_step (ram_bus_step base size) txns ram ram /\
    Forall scalar_ram_load_store_success txns.
Proof.
  intro Hram. set (eff := effective_priv cs priv access).
  destruct (translation_active cs eff) eqn:Hactive.
  2: { exists [], (TransOk va tlb). split; [now apply TransDirect_Bare|].
       split; constructor. }
  destruct (sv39_va_canonical va) eqn:Hcanon.
  2: { exists [], (TransFault (page_fault_exc access)).
       split; [now apply TransDirect_NonCanonical|]. split; constructor. }
  destruct (tlb_direct_lookup tlb (satp_asid (csr_satp cs)) va) as [e|] eqn:Hlookup.
  - destruct (pte_check_perm cs eff access (tlb_pte e)) eqn:Hpermission.
    + exists [], (TransOk (pte_compose_paddr (tlb_level e) (tlb_pte e) va) tlb).
      split; [eapply TransDirect_TlbHitOk; eassumption|]. split; constructor.
    + exists [], (TransFault (page_fault_exc access)).
      split; [eapply TransDirect_TlbHitFault; eassumption|]. split; constructor.
  - destruct (sv39_walk_has_matching_ram_trace cfg cs eff access va base size ram Hram
      2 (satp_ppn (csr_satp cs))) as (txns & Hbus & Hsuccess & [(lvl & pte & Hwalk)|(exc & Hwalk)]).
    + eexists txns, _. split; [eapply TransDirect_PtwOk; eassumption|now split].
    + exists txns, (TransFault exc). split; [eapply TransDirect_PtwFault; eassumption|now split].
Qed.

Corollary scalar_sail_board_direct_translation_total ram_size hid cs tlb priv access va ram :
  let board := sail_rva20s64_board_config ram_size in
  0 < ram_size <= 0x80000000 ->
  exists txns result,
    translate_addr_direct (board_to_platform_cfg board hid) cs tlb priv access va txns result /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) txns ram ram /\
    Forall scalar_ram_load_store_success txns.
Proof.
  intros board Hsize. apply direct_translation_has_matching_ram_trace.
  intros pa Hpm. exact (scalar_sail_board_pte_allow_implies_ram_range ram_size hid pa Hsize Hpm).
Qed.

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  Sv39Equiv Sv39EquivValidity Sv39EquivValidityRun Sv39EquivPteRead Sv39EquivPtw
  Sv39EquivWalkRun Sv39EquivWalkBody Sv39TranslateWrapper.

Import ListNotations Sv39Equiv Sv39EquivValidity Sv39EquivValidityRun
  Sv39EquivPteRead Sv39EquivPtw Sv39EquivWalkRun.
Open Scope Z_scope.

Definition sv39_ad_missing (access : AccessType) (pte : word64) : Prop :=
  pte_A pte = false \/ (access = AccStore /\ pte_D pte = false).

(** Set A and D for the pure comparison of privilege and R/W/X permissions. *)
Definition sv39_pte_with_ad (pte : word64) : word64 :=
  bv_or pte (Z_to_bv 64 0xc0).

Local Lemma sv39_pte_with_ad_bit pte i :
  bv_bit (sv39_pte_with_ad pte) i =
  (bv_bit pte i || bv_bit (Z_to_bv 64 0xc0) i)%bool.
Proof.
  unfold sv39_pte_with_ad, bv_bit. now rewrite bv_or_unsigned, Z.lor_spec.
Qed.

Local Lemma sv39_pte_with_ad_low pte i :
  (i < 6)%N -> bv_bit (sv39_pte_with_ad pte) i = bv_bit pte i.
Proof.
  intro Hi. rewrite sv39_pte_with_ad_bit.
  assert (Hmask : bv_bit (Z_to_bv 64 0xc0) i = false).
  { change (Z.testbit (Z.shiftl 3 6) (Z.of_N i) = false).
    apply Z.shiftl_spec_low; lia. }
  now rewrite Hmask, orb_false_r.
Qed.

Local Lemma sv39_pte_with_ad_reserved pte :
  bv_extract 54 10 (sv39_pte_with_ad pte) = bv_extract 54 10 pte.
Proof.
  unfold sv39_pte_with_ad. apply bv_eq.
  rewrite !bv_extract_unsigned, bv_or_unsigned.
  change (bv_unsigned (Z_to_bv 64 0xc0)) with 0xc0.
  apply (f_equal (bv_wrap 10)).
  apply Z.bits_inj_iff'. intros i Hi.
  rewrite !Z.shiftr_spec by lia.
  rewrite Z.lor_spec.
  replace (Z.testbit 0xc0 (i + Z.of_N 54)) with false.
  - apply orb_false_r.
  - symmetry. apply Z.bits_above_log2; [lia|change (7 < i + 54); lia].
Qed.

Theorem sail_sv39_permission_eq_ignoring_ad cs priv vm_priv access vm_access pte :
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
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
    rewrite sv39_pte_with_ad_reserved, !sv39_pte_with_ad_low by lia.
    exact Hshape. }
  assert (HA : pte_A (sv39_pte_with_ad pte) = true).
  { unfold pte_A. rewrite sv39_pte_with_ad_bit.
    change (bv_bit (Z_to_bv 64 0xc0) 6) with true. apply orb_true_r. }
  assert (HD : vm_access = AccStore -> pte_D (sv39_pte_with_ad pte) = true).
  { intros _. unfold pte_D. rewrite sv39_pte_with_ad_bit.
    change (bv_bit (Z_to_bv 64 0xc0) 7) with true. apply orb_true_r. }
  rewrite <- (sail_sv39_permission_eq cs priv vm_priv access vm_access
    (sv39_pte_with_ad pte) Hpriv Haccess Hshape_ad HA HD).
  unfold Sail.check_PTE_permission, flags_of. cbn beta zeta.
  rewrite !pte_U_eq, !pte_R_eq, !pte_W_eq, !pte_X_eq.
  unfold pte_U, pte_R, pte_W, pte_X.
  now rewrite !sv39_pte_with_ad_low by lia.
Qed.

Lemma sv39_permission_with_ad_only cs priv access pte :
  access <> AccAMO ->
  pte_check_perm cs priv access (sv39_pte_with_ad pte) = true ->
  pte_check_perm cs priv access pte = false ->
  sv39_ad_missing access pte.
Proof.
  intros Hscalar Hallow Hdeny.
  unfold pte_check_perm, pte_U, pte_R, pte_W, pte_X in Hallow, Hdeny.
  rewrite !sv39_pte_with_ad_low in Hallow by lia.
  assert (HA : pte_A (sv39_pte_with_ad pte) = true).
  { unfold pte_A. rewrite sv39_pte_with_ad_bit.
    change (bv_bit (Z_to_bv 64 0xc0) 6) with true. apply orb_true_r. }
  assert (HD : pte_D (sv39_pte_with_ad pte) = true).
  { unfold pte_D. rewrite sv39_pte_with_ad_bit.
    change (bv_bit (Z_to_bv 64 0xc0) 7) with true. apply orb_true_r. }
  rewrite HA, HD in Hallow.
  destruct access; try contradiction;
    destruct (pte_A pte) eqn:Ha; try now left;
    try solve [exfalso; congruence].
  destruct (pte_D pte) eqn:Hd; [congruence|now right].
Qed.

Local Lemma sv39_ad_missing_denies cs priv access pte :
  sv39_ad_missing access pte -> pte_check_perm cs priv access pte = false.
Proof.
  unfold sv39_ad_missing, pte_check_perm.
  intros [HA | [-> HD]].
  - now rewrite HA, andb_false_r.
  - now rewrite HD, !andb_false_r.
Qed.

(** The walks share all checked reads. At the aligned leaf, the ordinary
    Sail permission check succeeds independently of the missing A/D bits. *)
Inductive sv39_ad_fault_walk_reads cfg cs vm_access access priv base size va s ram :
    nat -> mword 44 -> list BusTxn -> word64 -> Prop :=
| Sv39AdFaultReadsLeaf level table pte :
    sv39_paired_pte_read cfg cs base size va s ram level table pte ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = true ->
    pte_superpage_aligned (level_of_nat level) pte = true ->
    Sail.check_PTE_permission access priv ST.S_Stage
      (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
      (flags_of pte) (ext_of pte) tt = ST.returnM (ST.PTE_Check_Success tt) ->
    sv39_ad_missing vm_access pte ->
    sv39_ad_fault_walk_reads cfg cs vm_access access priv base size va s ram level table
      [(BusLoad (sv39_walk_pte_address va level table) W8 RPTW, BusOk pte)] pte
| Sv39AdFaultReadsNext level table pte next leaf_pte :
    sv39_paired_pte_read cfg cs base size va s ram (S level) table pte ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = false ->
    pte_A pte = false -> pte_D pte = false -> pte_U pte = false ->
    sv39_ad_fault_walk_reads cfg cs vm_access access priv base size va s ram
      level (sail_sv39_next_table pte) next leaf_pte ->
    sv39_ad_fault_walk_reads cfg cs vm_access access priv base size va s ram (S level) table
      ((BusLoad (sv39_walk_pte_address va (S level) table) W8 RPTW, BusOk pte) :: next)
      leaf_pte.

Corollary sv39_ad_fault_reads_leaf_from_permission cfg cs vm_priv vm_access access priv
    base size va s ram level table pte :
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  sv39_paired_pte_read cfg cs base size va s ram level table pte ->
  pte_is_valid_shape pte = true ->
  pte_is_leaf pte = true ->
  pte_superpage_aligned (level_of_nat level) pte = true ->
  pte_check_perm cs vm_priv vm_access (sv39_pte_with_ad pte) = true ->
  sv39_ad_missing vm_access pte ->
  sv39_ad_fault_walk_reads cfg cs vm_access access priv base size va s ram level table
    [(BusLoad (sv39_walk_pte_address va level table) W8 RPTW, BusOk pte)] pte.
Proof.
  intros Hpriv Haccess Hread Hshape Hleaf Halign Hallow Hmissing.
  apply Sv39AdFaultReadsLeaf; try assumption.
  now rewrite (sail_sv39_permission_eq_ignoring_ad cs priv vm_priv access vm_access
    pte Hpriv Haccess Hshape), Hallow.
Qed.

Theorem sv39_ad_fault_walk_agrees cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_pte access priv :
  (level < 3)%nat ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  sv39_ad_fault_walk_reads cfg cs vm_access access priv base size va s ram
    level table txns leaf_pte ->
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    txns None (Some (page_fault_exc vm_access)) /\
  sv39_ad_missing vm_access leaf_pte /\
  exists tr (out_at : bool -> ST.PTW_Output 39),
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
      sail_run (registers_and_pte_reads base size)
        (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
          (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
          table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
        (s, ram) (Values.Ok (out_at global, tt)) (s, ram) tr) /\
    ptw_read_txns base size tr = txns /\
    (forall global, ST.PTW_Output_pte (out_at global) = leaf_pte).
Proof.
  intros Hlevel Hsse Hpbmt Hreads.
  induction Hreads as [level table pte Hbus Hshape Hleaf Halign Hperm Hmissing
    |level table pte next leaf_pte Hbus Hshape Hleaf HA HD HU Htail IH].
  - destruct Hbus as [Hpmp Hpma [tr [Hread Htrace]]].
    split.
    { apply PTW_LeafFault; try assumption.
      right. now apply sv39_ad_missing_denies. }
    split; [exact Hmissing|].
    rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
    destruct (sail_sv39_rec_leaf_success_from_permission base size va table level access priv
      cs s ram pte tr Hlevel Hsse Hpbmt Hshape Hleaf Halign Hperm Hread)
      as [out [Hrun Hout]].
    exists out, (sail_sv39_leaf_output level va table pte).
    split; [exact Hrun|]. split; [now rewrite Hout|reflexivity].
  - destruct Hbus as [Hpmp Hpma [tr [Hread Htrace]]].
    destruct (IH ltac:(lia)) as [Hvm [Hmissing [tail_trace [tail_out [Htail_run
      [Htail_trace Hfields]]]]]].
    split.
    { rewrite sail_sv39_next_table_unsigned in Hvm. now apply PTW_NonLeafStep. }
    split; [exact Hmissing|].
    assert (Hvalid : vm_pte_valid pte = true).
    { unfold vm_pte_valid. now rewrite Hshape, Hleaf, HA, HD, HU. }
    assert (Hnonleaf : Sail.pte_is_non_leaf (flags_of pte) = true).
    { unfold flags_of. rewrite pte_leaf_eq in Hleaf by exact Hshape.
      now apply Bool.negb_false_iff in Hleaf. }
    rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
    destruct (sail_sv39_rec_nonleaf_run_global base size va table level access priv
      (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
      s ram pte tr tail_trace (fun global => Values.Ok (tail_out global, tt))
      ltac:(lia) Hsse Hpbmt Hvalid Hnonleaf Hread Htail_run) as [out [Hrun Hout]].
    exists out, (fun global => tail_out
      (global || @eq_vec 1 (Sail._get_PTE_Flags_G (flags_of pte)) ('b"1"))).
    split; [exact Hrun|].
    split; [now rewrite Hout, Htrace, Htail_trace|].
    intro global. apply Hfields.
Qed.

(** In the Svade profile the Sail walk succeeds, and the same trace exits
    the TLB miss as an A/D page fault, with registers and RAM preserved. *)
Theorem sv39_ad_fault_tlb_miss_agrees cfg cs vm_priv vm_access base size va s ram
    table txns leaf_pte access priv asid vmid :
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  sv39_ad_fault_walk_reads cfg cs vm_access access priv base size va s ram
    2%nat table txns leaf_pte ->
  sv39_ptw cfg cs vm_priv vm_access va 2%nat (bv_unsigned table)
    txns None (Some (page_fault_exc vm_access)) /\
  exists tr (out : ST.PTW_Output 39),
    ST.PTW_Output_pte out = leaf_pte /\
    sail_run (registers_and_pte_reads base size)
      (Sail.pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
        (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
        table 2 false ST.S_Stage tt)
      (s, ram) (Values.Ok (out, tt)) (s, ram) tr /\
    sail_run (registers_and_pte_reads base size)
      (Sail.translate_TLB_miss 39 asid vmid table (@to_sail_word 27 (va_vpn va)) access priv
        (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
        ST.S_Stage tt)
      (s, ram) (Values.Err (ST.PTW_PTE_Needs_Update tt, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = txns.
Proof.
  intros Hpriv Haccess Hsse Hpbmt Hreads.
  destruct (sv39_ad_fault_walk_agrees cfg cs vm_priv vm_access base size va s ram
    2%nat table txns leaf_pte access priv ltac:(lia) Hsse Hpbmt Hreads)
    as [Hvm [Hmissing [tr [out_at [Hrun [Htrace Hpte]]]]]].
  split; [exact Hvm|].
  exists tr, (out_at false). split; [apply Hpte|].
  split; [apply Hrun|]. split; [|exact Htrace].
  apply (sail_translate_tlb_miss_sv39_ad_fault base size asid vmid table _ access priv
    vm_access _ _ s ram (out_at false) tr Haccess).
  - now rewrite Hpte.
  - apply Hrun.
Qed.

Theorem sail_sv39_ad_fault_exception_context va access vm_access gpa :
  sv39_permission_access vm_access access ->
  exists context,
    Sail.build_exception_context (ST.Virtaddr va) gpa access
      (ST.PTW_PTE_Needs_Update tt) ST.S_Stage = ST.returnM context /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code (page_fault_exc vm_access)) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false.
Proof.
  intros []. all: eexists; repeat split; try reflexivity;
    change (bv_zero_extend 64 va = va); apply bv_zero_extend_idemp.
Qed.

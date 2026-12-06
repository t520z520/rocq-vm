(** * Generated Sv39 leaf and recursive walk for LR/SC Data accesses *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  Sv39Equiv Sv39EquivAddress Sv39EquivPteRead Sv39EquivValidity Sv39EquivValidityRun
  Sv39EquivPtw Sv39EquivWalkRun Sv39EquivWalkBody Sv39EquivAtomicPermission.
Import ListNotations Sv39Equiv Sv39EquivAddress Sv39EquivPteRead Sv39EquivValidity Sv39EquivValidityRun
  Sv39EquivPtw Sv39EquivWalkRun.
Open Scope Z_scope.

Local Lemma sv39_walk_global_flag_eq pte :
  @eq_vec 1 (Sail._get_PTE_Flags_G (flags_of pte)) ('b"1") = pte_G pte.
Proof.
  unfold flags_of, Sail._get_PTE_Flags_G.
  rewrite pte_flags_of_word64_eq, slice_bit5_8, sail_one_test_bit.
  apply bv_bit_extract_low. lia.
Qed.

Theorem sv39_atomic_success_walk_fields_and_global_agree cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte access priv :
  (level < 3)%nat ->
  sv39_permission_priv vm_priv priv ->
  sv39_atomic_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  sv39_success_walk_reads cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte ->
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    txns (Some (level_of_nat leaf_level, leaf_pte)) None /\
  exists tr (out_at : bool -> ST.PTW_Output 39),
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
      sail_run (registers_and_pte_reads base size)
        (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
          (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
          table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
        (s, ram) (Values.Ok (out_at global, tt)) (s, ram) tr) /\
    ptw_read_txns base size tr = txns /\
    (forall global,
      ST.PTW_Output_pte (out_at global) = leaf_pte /\
      ST.PTW_Output_level (out_at global) = Z.of_nat leaf_level /\
      sail_final_paddr (ST.PTW_Output_ppn (out_at global)) va =
        pte_compose_paddr (level_of_nat leaf_level) leaf_pte va /\
      ST.PTW_Output_pbmt (out_at global) = ST.PBMT_PMA /\
      ST.PTW_Output_ppn (out_at global) = sail_sv39_leaf_ppn leaf_level va leaf_pte /\
      ST.PTW_Output_global (out_at global) = (global || sv39_walk_has_global txns)%bool).
Proof.
  intros Hlevel Hpriv Haccess Hsse Hpbmt Hreads.
  induction Hreads as [level table pte Hbus Hshape Hleaf Halign Hallow
     |level table pte next leaf_level leaf_pte Hbus Hshape Hleaf HA HD HU Htail IH].
  - destruct Hbus as [Hpmp Hpma [tr [Hread Htrace]]].
    split; [now apply PTW_LeafOk|].
    assert (HA : pte_A pte = true).
    { unfold pte_check_perm in Hallow.
      apply Bool.andb_true_iff in Hallow as [_ Had].
      now apply Bool.andb_true_iff in Had as [HA _]. }
    assert (HD : (vm_access = AccStore \/ vm_access = AccAMO) -> pte_D pte = true).
    { unfold pte_check_perm in Hallow.
      apply Bool.andb_true_iff in Hallow as [_ Had].
      apply Bool.andb_true_iff in Had as [_ HD].
      intros [-> | ->]; exact HD. }
    rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
    pose proof (sail_sv39_atomic_permission_eq cs priv vm_priv access vm_access pte
      Hpriv Haccess Hshape HA HD) as Hperm.
    rewrite Hallow in Hperm.
    destruct (sail_sv39_rec_leaf_success_from_permission base size va table level access priv
      cs s ram pte tr Hlevel Hsse Hpbmt Hshape Hleaf Halign Hperm Hread)
      as [out [Hrun Hout]].
    exists out, (sail_sv39_leaf_output level va table pte).
    split; [exact Hrun|]. split; [now rewrite Hout|].
    intro global. repeat split; try reflexivity.
    + now apply sail_sv39_leaf_paddr_agrees.
    + cbn [sail_sv39_leaf_output ST.PTW_Output_global sv39_walk_has_global existsb].
      now rewrite sv39_walk_global_flag_eq, Bool.orb_false_r.
  - destruct Hbus as [Hpmp Hpma [tr [Hread Htrace]]].
    destruct (IH ltac:(lia)) as [Hvm [tail_trace [tail_out [Htail_run [Htail_trace Hfields]]]]].
    split.
    { rewrite sail_sv39_next_table_unsigned in Hvm. now apply PTW_NonLeafStep. }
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
    intro global.
    destruct (Hfields (global || @eq_vec 1 (Sail._get_PTE_Flags_G (flags_of pte)) ('b"1")))
      as [Hpte [Hlvl [Hpa [Hpbmt_out [Hppn Hglobal]]]]].
    repeat split; try assumption.
    rewrite Hglobal. cbn [sv39_walk_has_global existsb].
    now rewrite sv39_walk_global_flag_eq, Bool.orb_assoc.
Qed.

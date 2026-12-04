From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Bitfield SailBareTranslate.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamReadAdapter Sv39EquivPteRead
  Sv39EquivValidity Sv39EquivPtw Sv39EquivWalkRun Sv39EquivWalkBody Sv39TranslateWrapper.

Import ListNotations Sv39EquivPteRead Sv39EquivValidity Sv39EquivPtw Sv39EquivWalkRun.
Open Scope Z_scope.

Local Lemma sv39_tlb_get_pte_full ent :
  Sail.tlb_get_pte 8 ent = ST.TLB_Entry_pte ent.
Proof.
  unfold Sail.tlb_get_pte, subrange_vec_dec. rewrite !autocast_refl.
  unfold to_word_idx, MachineWord.slice. rewrite MachineWord.cast_idx_refl.
  apply Bitfield.extract_all.
Qed.

Local Lemma sv39_hit_register_run base size ram A (m : ST.M A) s x tr :
  sail_run (with_registers reject_effects) m s x s tr ->
  sail_run (registers_and_pte_reads base size) m (s, ram) x (s, ram) tr /\
  ptw_read_txns base size tr = [].
Proof.
  intro Hrun. split.
  - apply (sail_run_embed (with_registers reject_effects)
      (registers_and_pte_reads base size) (fun s => (s, ram))); [|exact Hrun].
    intros T oc st ans st' H. destruct oc; try discriminate H;
      cbn [with_registers registers_and_pte_reads with_pte_ram_reads
        registers_and_ram_reads with_registers_and_bus] in *;
      injection H as <- <-; reflexivity.
  - induction Hrun as [|T oc k st value sm result finish trace Hhandle Hrun IH].
    + reflexivity.
    + destruct oc; try discriminate Hhandle; exact IH.
Qed.

(** A valid permitted cached leaf already has the required A/D bits. The
    successful hit returns the cached PPN and PBMT after the validation reads,
    with no TLB update or page-table transaction. *)
Theorem sail_sv39_tlb_hit_body_success base size s ram cs vm_priv vm_access priv access
    asid vmid vpn index ent (pte : word64) :
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  ST.TLB_Entry_pte ent = pte ->
  pte_is_valid_shape pte = true ->
  pte_is_leaf pte = true ->
  pte_check_perm cs vm_priv vm_access pte = true ->
  exists tr, sail_run (registers_and_pte_reads base size)
    (Sail.translate_TLB_hit 39 asid vmid vpn access priv
      (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
      index ent ST.S_Stage tt)
    (s, ram) (Values.Ok (Sail.tlb_get_ppn 39 ent vpn, Sail.tlb_get_pbmt ent, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intros Hpriv Haccess Hsse Hpbmt Hpte Hshape Hleaf Hallow.
  pose proof Hallow as Had. unfold pte_check_perm in Had.
  apply Bool.andb_true_iff in Had as [_ Had].
  pose proof Had as Hbits. apply Bool.andb_true_iff in Hbits as [HA HD].
  assert (HDstore : vm_access = AccStore -> pte_D pte = true).
  { intro Hstore. subst vm_access. exact HD. }
  pose proof (sail_sv39_permission_eq cs priv vm_priv access vm_access pte
    Hpriv Haccess Hshape HA HDstore) as Hperm.
  rewrite Hallow in Hperm.
  pose proof (sail_sv39_ad_check (ST.TLB_Entry_pteAddr ent) vm_access access pte Haccess) as Hupdate.
  rewrite Had in Hupdate.
  destruct (pte_is_invalid_sail_run pte s Hsse Hpbmt) as [tr Hvalid].
  rewrite sail_invalid_profile_core_eq in Hvalid.
  unfold vm_pte_valid in Hvalid. rewrite Hshape, Hleaf in Hvalid.
  change (negb true) with false in Hvalid.
  exists tr. apply sv39_hit_register_run.
  unfold Sail.translate_TLB_hit. cbn beta zeta.
  change (Sail.tlb_get_pte _ ent) with (Sail.tlb_get_pte 8 ent).
  rewrite sv39_tlb_get_pte_full, Hpte.
  rewrite <- (app_nil_r tr).
  eapply sail_run_bind with (v := false); [exact Hvalid |]. cbn beta iota.
  lazymatch goal with
  | |- sail_run _ (ST.Defs.bind ?guard _) _ _ _ _ =>
    replace guard with (ST.returnM (ST.PTE_Check_Success tt)) by (symmetry; exact Hperm)
  end.
  rewrite SailBareTranslate.bind_return. cbn beta iota.
  lazymatch goal with
  | |- sail_run _ (ST.Defs.bind ?update _) _ _ _ _ =>
    replace update with (ST.returnM (@Values.Ok (option word64) ST.PTW_Error None))
      by (symmetry; exact Hupdate)
  end.
  constructor.
Qed.

Theorem sail_translate_sv39_from_tlb_hit base size asid vmid table vpn access priv
    mxr do_sum index ent s ram result t_lookup t_hit :
  sail_run (registers_and_pte_reads base size) (Sail.lookup_TLB 39 asid vmid vpn ST.S_Stage)
    (s, ram) (Some (index, ent)) (s, ram) t_lookup ->
  sail_run (registers_and_pte_reads base size)
    (Sail.translate_TLB_hit 39 asid vmid vpn access priv mxr do_sum index ent ST.S_Stage tt)
    (s, ram) result (s, ram) t_hit ->
  sail_run (registers_and_pte_reads base size)
    (Sail.translate 39 asid vmid table vpn access priv mxr do_sum ST.S_Stage tt)
    (s, ram) result (s, ram) (t_lookup ++ t_hit).
Proof.
  intros Hlookup Hhit. unfold Sail.translate.
  eapply sail_run_bind; [exact Hlookup | exact Hhit].
Qed.

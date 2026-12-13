From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge PCBridge ClockBridge
  SailPostlude SailIrqUpdate ActiveOpImm Sv39Equiv SailWordOps JumpAlignment.

Open Scope Z_scope.

Definition sail_privilege_of (p : PrivilegeMode) : ST.Privilege :=
  match p with PrivM => ST.Machine | PrivS => ST.Supervisor | PrivU => ST.User end.

Definition R_privilege (h : HartState) (s : ST.regstate) : Prop :=
  ST.register_lookup SailPostlude.sail_priv_reg s = sail_privilege_of (hart_priv h).

(* Plain stored fields used by machine interrupt/trap proofs. In particular
   raw Sail mip is deliberately not identified with a handwritten CSR field:
   its architectural read incorporates platform inputs and synthesized bits. *)
Record R_machine_csrs (cs : CsrState) (s : ST.regstate) : Prop := {
  R_mc_misa : ST.register_lookup SailPostlude.sail_misa_reg s = csr_misa cs;
  R_mc_mstatus : ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs;
  R_mc_mie : ST.register_lookup (ST.R_bitvector_64 ST.mie) s = csr_mie cs;
  R_mc_mideleg : ST.register_lookup (ST.R_bitvector_64 ST.mideleg) s = csr_mideleg cs;
  R_mc_medeleg : ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s = csr_medeleg cs;
  R_mc_mtvec : ST.register_lookup (ST.R_bitvector_64 ST.mtvec) s = csr_mtvec cs;
  R_mc_mepc : ST.register_lookup (ST.R_bitvector_64 ST.mepc) s = csr_mepc cs;
  R_mc_mcause : ST.register_lookup (ST.R_bitvector_64 ST.mcause) s = csr_mcause cs;
  R_mc_mtval : ST.register_lookup (ST.R_bitvector_64 ST.mtval) s = csr_mtval cs;
}.

Lemma machine_csrs_sail_write_mip h s mip :
  R_privilege h s ->
  R_machine_csrs (hart_csr h) s ->
  let s' := ST.register_set SailIrqUpdate.r_mip mip s in
  R_privilege h s' /\ R_machine_csrs (hart_csr h) s'.
Proof.
  intros Hp Hcs s'.
  unfold R_privilege in *.
  destruct Hcs.
  split; [|constructor];
    unfold s'; rewrite register_lookup_set_other by reflexivity; assumption.
Qed.

Lemma machine_csrs_sail_sample h s :
  R_privilege h s ->
  R_machine_csrs (hart_csr h) s ->
  let s' := sample_retirement_state s in
  R_privilege h s' /\ R_machine_csrs (hart_csr h) s'.
Proof.
  intros Hp Hcs s'.
  unfold R_privilege in *.
  destruct Hcs.
  split; [|constructor];
    unfold s'; rewrite sample_retirement_lookup_other by reflexivity; assumption.
Qed.

Lemma machine_csrs_sail_setup h s next :
  R_privilege h s ->
  R_machine_csrs (hart_csr h) s ->
  let s' := put_sail_nextpc (sample_retirement_state (quiescent_irq_state s)) next in
  R_privilege h s' /\ R_machine_csrs (hart_csr h) s'.
Proof.
  intros Hp Hcs s'.
  unfold R_privilege in *.
  destruct Hcs.
  split; [|constructor];
    unfold s', put_sail_nextpc, quiescent_irq_state;
    rewrite register_lookup_set_other, sample_retirement_lookup_other,
      SailIrqUpdate.update_mip_state_lookup_other by reflexivity;
    assumption.
Qed.

Lemma sail_mstatus_MIE_agrees cs s :
  R_machine_csrs cs s ->
  @eq_vec 1 (Sail._get_Mstatus_MIE (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s))
    ('b"1") = bv_bit (csr_mstatus cs) mstatus_MIE_bit.
Proof.
  intro Hcs. rewrite (R_mc_mstatus _ _ Hcs).
  unfold Sail._get_Mstatus_MIE, subrange_vec_dec.
  rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  exact (Sv39Equiv.sail_one_test_bit 64 mstatus_MIE_bit (csr_mstatus cs)).
Qed.

Lemma sail_mstatus_TW_agrees cs s :
  R_machine_csrs cs s ->
  @eq_vec 1 (Sail._get_Mstatus_TW (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s))
    ('b"1") = bv_bit (csr_mstatus cs) mstatus_TW_bit.
Proof.
  intro Hcs. rewrite (R_mc_mstatus _ _ Hcs).
  unfold Sail._get_Mstatus_TW, subrange_vec_dec.
  rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  exact (Sv39Equiv.sail_one_test_bit 64 mstatus_TW_bit (csr_mstatus cs)).
Qed.

Lemma related_misa_c cs s :
  R_machine_csrs cs s ->
  (sail_misa_c_enabled s <-> bv_bit (csr_misa cs) 2 = true).
Proof.
  intro Hcs. unfold sail_misa_c_enabled.
  rewrite (R_mc_misa _ _ Hcs).
  replace (Z_to_bv 1 1) with (('b"1") : bv 1) by (apply bv_eq; reflexivity).
  rewrite <- (@eq_vec_true_iff 1).
  unfold Sail._get_Misa_C, subrange_vec_dec.
  rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  rewrite <- (Sv39Equiv.sail_one_test_bit 64 2 (csr_misa cs)).
  reflexivity.
Qed.

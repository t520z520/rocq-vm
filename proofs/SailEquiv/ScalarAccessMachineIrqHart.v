(** * Full hart state for a generated nondelegated interrupt trap *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge
  HartStateEquiv MachineRegisterEquiv TrapEquivProjection TrapEquivRegisters
  TrapEquivEntry EcallEbreakEquiv IrqEquivSelect ScalarAccessMachineIrqHandler.

Open Scope Z_scope.

Lemma generated_machine_irq_cause_agrees irq s :
  generated_machine_irq_cause (sail_interrupt_of irq) s =
    bv_or (Z_to_bv 64 (Z.shiftl 1 63)) (Z_to_bv 64 (interrupt_code irq)).
Proof.
  unfold generated_machine_irq_cause. rewrite update_zero_63.
  erewrite extract_update_slice_same by lia.
  destruct irq; apply bv_eq; vm_compute; reflexivity.
Qed.

Lemma machine_irq_post_state_frame intr s pc r :
  r <> mcause_mti_reg ->
  r <> TrapEquivRegisters.mstatus_reg ->
  r <> mepc_reg ->
  r <> mtval_reg ->
  r <> mtval2_reg ->
  r <> mtinst_reg ->
  r <> priv_reg ->
  ST.register_lookup r (machine_irq_post_state intr s pc) = ST.register_lookup r s.
Proof.
  intros Hcause Hstatus Hepc Hval Hval2 Hinst Hpriv.
  unfold machine_irq_post_state. cbn beta zeta.
  repeat rewrite register_lookup_set_other by (apply register_beq_false_of_neq; assumption).
  reflexivity.
Qed.

Local Ltac machine_irq_lookup :=
  unfold machine_irq_post_state; cbn beta zeta;
  repeat rewrite register_lookup_set_other by reflexivity;
  rewrite register_lookup_set_same.

Theorem sail_machine_irq_body_R_hart h s irq :
  let code := interrupt_code irq in
  let body := trap_body_hart h true code (Z_to_bv 64 0) in
  let inner := machine_irq_post_state (sail_interrupt_of irq) s (hart_pc h) in
  R_hart h s ->
  (negb (bool_decide (hart_priv h = PrivM)) &&
    bv_bit (csr_mideleg (hart_csr h)) (Z.to_N code))%bool = false ->
  legalize_epc (hart_pc h) = hart_pc h ->
  bv_bit (csr_mstatus (hart_csr h)) 39 = false ->
  bv_bit (csr_mstatus (hart_csr h)) 38 = false ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  R_hart body (put_sail_pc inner (hart_pc body)).
Proof.
  intros code body inner Hrel Hnondeleg Hepc Hmpv Hgva Hsd.
  assert (Hpc : sail_pc (put_sail_pc inner (hart_pc body)) = hart_pc body)
    by apply sail_pc_put_pc.
  assert (Hpriv : ST.register_lookup sail_priv_reg_eb (put_sail_pc inner (hart_pc body)) =
      TrapEquivProjection.sail_privilege_of (hart_priv body)).
  { rewrite put_sail_pc_lookup_other by discriminate.
    change (ST.register_lookup priv_reg (machine_irq_post_state (sail_interrupt_of irq)
      s (hart_pc h)) = TrapEquivProjection.sail_privilege_of (hart_priv body)).
    machine_irq_lookup. unfold body, trap_body_hart, take_trap. now rewrite Hnondeleg. }
  assert (Hmstatus : ST.register_lookup sail_mstatus_reg (put_sail_pc inner (hart_pc body)) =
      csr_mstatus (hart_csr body)).
  { rewrite put_sail_pc_lookup_other by discriminate.
    change (ST.register_lookup TrapEquivRegisters.mstatus_reg
      (machine_irq_post_state (sail_interrupt_of irq) s (hart_pc h)) = csr_mstatus (hart_csr body)).
    machine_irq_lookup.
    change (sync_post_mstatus_word (ST.register_lookup sail_mstatus_reg s)
      (ST.register_lookup sail_priv_reg_eb s) = csr_mstatus (hart_csr body)).
    assert (Hrelated_ms : ST.register_lookup sail_mstatus_reg s = csr_mstatus (hart_csr h)).
    { exact (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)). }
    rewrite Hrelated_ms.
    pose proof (R_hart_privilege _ _ Hrel) as Hrelated_priv.
    change (ST.register_lookup sail_priv_reg_eb s =
      TrapEquivProjection.sail_privilege_of (hart_priv h)) in Hrelated_priv.
    rewrite Hrelated_priv.
    assert (Hpbits : Sail.privLevel_to_bits
      (TrapEquivProjection.sail_privilege_of (hart_priv h)) = priv_to_bv (hart_priv h))
      by (destruct (hart_priv h); reflexivity).
    assert (Hvirt : Sail.privLevel_is_virtual
      (TrapEquivProjection.sail_privilege_of (hart_priv h)) = false)
      by (destruct (hart_priv h); reflexivity).
    rewrite (sync_mstatus_word_eq _ _ _ Hpbits Hvirt Hmpv Hgva).
    unfold body, trap_body_hart, take_trap. rewrite Hnondeleg.
    change (take_trap_mstatus_pre (csr_mstatus (hart_csr h)) (hart_priv h) =
      mstatus_sync_sd (take_trap_mstatus_pre (csr_mstatus (hart_csr h)) (hart_priv h))).
    symmetry. now apply take_trap_mstatus_pre_preserves_sd. }
  assert (Hsaved : ST.register_lookup sail_mepc_reg (put_sail_pc inner (hart_pc body)) =
      csr_mepc (hart_csr body)).
  { rewrite put_sail_pc_lookup_other by discriminate.
    change (ST.register_lookup mepc_reg (machine_irq_post_state (sail_interrupt_of irq)
      s (hart_pc h)) = csr_mepc (hart_csr body)).
    machine_irq_lookup. unfold body, trap_body_hart, take_trap.
    rewrite Hnondeleg. cbn beta iota zeta. now rewrite Hepc. }
  assert (Hcause : ST.register_lookup sail_mcause_reg (put_sail_pc inner (hart_pc body)) =
      csr_mcause (hart_csr body)).
  { rewrite put_sail_pc_lookup_other by discriminate.
    change (ST.register_lookup mcause_mti_reg (machine_irq_post_state (sail_interrupt_of irq)
      s (hart_pc h)) = csr_mcause (hart_csr body)).
    rewrite machine_irq_post_state_mcause, generated_machine_irq_cause_agrees.
    unfold body, trap_body_hart, take_trap. now rewrite Hnondeleg. }
  assert (Htval : ST.register_lookup sail_mtval_reg (put_sail_pc inner (hart_pc body)) =
      csr_mtval (hart_csr body)).
  { rewrite put_sail_pc_lookup_other by discriminate.
    change (ST.register_lookup mtval_reg (machine_irq_post_state (sail_interrupt_of irq)
      s (hart_pc h)) = csr_mtval (hart_csr body)).
    machine_irq_lookup. unfold body, trap_body_hart, take_trap. rewrite Hnondeleg.
    apply bv_eq. reflexivity. }
  eapply R_hart_trap_body_with_cause_nondelegated with (s := s); try eassumption.
  intros r Hmc Hms Hme Hmt Hmt2 Hmi Hp Hpc'.
  rewrite put_sail_pc_lookup_other by exact Hpc'.
  unfold inner. now apply machine_irq_post_state_frame.
Qed.

Lemma generated_machine_irq_vector_agrees irq s tvec :
  (bv_extract 0 2 tvec = Z_to_bv 2 0 \/ bv_extract 0 2 tvec = Z_to_bv 2 1) ->
  Sail.tvec_addr tvec (generated_machine_irq_cause (sail_interrupt_of irq) s) =
    Some (trap_vector_pc tvec true (interrupt_code irq)).
Proof.
  intro Hmode.
  rewrite generated_machine_irq_cause_agrees.
  unfold Sail.tvec_addr, trap_vector_pc.
  rewrite get_Mtvec_Mode_extract.
  assert (Hbase : concat_vec (Sail._get_Mtvec_Base tvec) ('b"00") =
      bv_and tvec (bv_not (Z_to_bv 64 3))).
  { apply mtvec_base_eq. }
  rewrite Hbase.
  destruct Hmode as [Hd | Hv].
  - rewrite Hd. change (@bv_extract 64 0 2 tvec = Z_to_bv 2 0) in Hd.
    rewrite Hd. reflexivity.
  - rewrite Hv. change (@bv_extract 64 0 2 tvec = Z_to_bv 2 1) in Hv.
    rewrite Hv. destruct irq; reflexivity.
Qed.

(** * Symbolic MCAUSE and SCAUSE writes on the RVA20S64 profile *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord Instances.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge XRegBridge
  CsrEquiv_PlainRw CsrEquiv_TrapCsrs CsrEquiv_SepcScause CauseLegalizationFull.

Import ListNotations.
Open Scope Z_scope.

Local Instance scalar_cause_regidx_eq : EqDecision ST.regidx := ST.Decidable_eq_regidx.

Definition scalar_cause_addr (supervisor : bool) : mword 12 :=
  if supervisor then plain_scause_addr else trap_mcause_addr.

Definition scalar_cause_reg (supervisor : bool) : ST.register_bitvector_64 :=
  if supervisor then ST.scause else ST.mcause.

Definition scalar_cause_get (cs : CsrState) (supervisor : bool) : word64 :=
  if supervisor then csr_scause cs else csr_mcause cs.

Definition scalar_cause_lookup (s : ST.regstate) (supervisor : bool) : word64 :=
  ST.register_lookup (ST.R_bitvector_64 (scalar_cause_reg supervisor)) s.

Definition scalar_cause_set (s : ST.regstate) (supervisor : bool) (v : word64) : ST.regstate :=
  ST.register_set (ST.R_bitvector_64 (scalar_cause_reg supervisor)) v s.

Definition R_scalar_cause (cs : CsrState) (s : ST.regstate) (supervisor : bool) : Prop :=
  scalar_cause_lookup s supervisor = scalar_cause_get cs supervisor.

Theorem scalar_sail_cause_write_runs fallback s supervisor v :
  let w := legalize_cause_rva20s64 (scalar_cause_lookup s supervisor) v supervisor in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback) (Sail.write_CSR (scalar_cause_addr supervisor) v)
    s (@Values.Ok word64 unit w) (scalar_cause_set s supervisor w) tr.
Proof.
  destruct supervisor; cbn [scalar_cause_addr scalar_cause_lookup scalar_cause_set scalar_cause_reg].
  - intros Hpriv. apply sail_write_scause_legalized; [exact Hpriv |].
    apply legalize_cause_rva20s64_agrees.
  - intros _. apply sail_write_mcause_exact.
    rewrite legalize_cause_rva20s64_agrees. exists []. constructor.
Qed.

Theorem scalar_source_cause_write_value cs cs' supervisor v :
  csr_write cs PrivM (scalar_cause_addr supervisor) v = Some cs' ->
  scalar_cause_get cs' supervisor = legalize_cause_rva20s64 (scalar_cause_get cs supervisor) v supervisor.
Proof.
  destruct supervisor; cbn [scalar_cause_addr scalar_cause_get];
    intros Hwrite; inversion Hwrite; reflexivity.
Qed.

Theorem scalar_cause_write_agrees fallback s cs cs' supervisor v :
  let w := legalize_cause_rva20s64 (scalar_cause_get cs supervisor) v supervisor in
  R_scalar_cause cs s supervisor ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  csr_write cs PrivM (scalar_cause_addr supervisor) v = Some cs' ->
  exists tr,
    sail_run (with_registers fallback) (Sail.write_CSR (scalar_cause_addr supervisor) v)
      s (@Values.Ok word64 unit w) (scalar_cause_set s supervisor w) tr /\
    R_scalar_cause cs' (scalar_cause_set s supervisor w) supervisor.
Proof.
  intros w Hrel Hpriv Hwrite.
  pose proof (scalar_source_cause_write_value cs cs' supervisor v Hwrite) as Hvalue.
  destruct (scalar_sail_cause_write_runs fallback s supervisor v Hpriv) as [tr Hrun].
  unfold R_scalar_cause in Hrel |- *. rewrite Hrel in Hrun.
  exists tr. split; [exact Hrun |].
  rewrite Hvalue. unfold scalar_cause_lookup, scalar_cause_set.
  rewrite register_lookup_set_same. reflexivity.
Qed.

Local Lemma scalar_cause_csr_read_runs fallback s supervisor :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback) (Sail.read_CSR (scalar_cause_addr supervisor))
    s (scalar_cause_lookup s supervisor) s tr.
Proof.
  destruct supervisor; cbn [scalar_cause_addr scalar_cause_lookup scalar_cause_reg].
  - apply sail_read_scause_exact.
  - intros _. apply sail_read_mcause_exact.
Qed.

Local Lemma scalar_cause_csr_check_runs fallback s supervisor access :
  (supervisor = true -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result (scalar_cause_addr supervisor) ST.Machine access)
    s (ST.CSR_Check_OK tt) s tr.
Proof.
  destruct supervisor; cbn [scalar_cause_addr].
  - intros HS. apply check_CSR_result_scause_machine_all_runs, HS. reflexivity.
  - intros _. apply check_CSR_result_trap_always_ok_runs.
    destruct access; [apply check_CSR_mcause_machine_read | apply check_CSR_mcause_machine_write |
                      apply check_CSR_mcause_machine_rw].
Qed.

Local Lemma scalar_cause_addr_not_mip supervisor :
  @eq_vec 12 (scalar_cause_addr supervisor)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false.
Proof. destruct supervisor; vm_compute; reflexivity. Qed.

Local Lemma scalar_cause_addr_not_sip supervisor :
  @eq_vec 12 (scalar_cause_addr supervisor)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false.
Proof. destruct supervisor; vm_compute; reflexivity. Qed.

Theorem scalar_doCSR_cause_csrrw_runs fallback s supervisor rd src src_zero :
  let old := scalar_cause_lookup s supervisor in
  let w := legalize_cause_rva20s64 old src supervisor in
  let rd_zero := Instances.generic_eq (ST.Regidx rd) Sail.zreg in
  let wb := if rd_zero then Sail.zeros' 64 else old in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (supervisor = true -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_cause_addr supervisor) src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW rd_zero src_zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite (scalar_cause_set s supervisor w) rd wb) tr.
Proof.
  cbn zeta. intros Hpriv HS.
  assert (Hw : forall v, exists f tr,
    sail_run (with_registers fallback) (Sail.write_CSR (scalar_cause_addr supervisor) v) s
      (@Values.Ok word64 unit f)
      (scalar_cause_set s supervisor
        (legalize_cause_rva20s64 (scalar_cause_lookup s supervisor) v supervisor)) tr).
  { intro v. destruct (scalar_sail_cause_write_runs fallback s supervisor v Hpriv) as [tr Htr].
    eexists. exists tr. exact Htr. }
  destruct (doCSR_trap_csrrw_machine (scalar_cause_addr supervisor) (scalar_cause_reg supervisor)
    (fun old v => legalize_cause_rva20s64 old v supervisor) fallback s rd src src_zero
    (scalar_cause_lookup s supervisor) Hpriv
    (scalar_cause_addr_not_mip supervisor) (scalar_cause_addr_not_sip supervisor)
    (fun a => scalar_cause_csr_check_runs fallback s supervisor a HS)
    (scalar_cause_csr_read_runs fallback s supervisor Hpriv) Hw) as [tr Hrun].
  exists tr. destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg); exact Hrun.
Qed.

Theorem scalar_execute_cause_csrrw_runs fallback s supervisor rs1 rd :
  let old := scalar_cause_lookup s supervisor in
  let w := legalize_cause_rva20s64 old (sail_xread s rs1) supervisor in
  let wb := if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64 else old in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (supervisor = true -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute_CSRReg (scalar_cause_addr supervisor) (ST.Regidx rs1) (ST.Regidx rd) ST.CSRRW)
    s Sail.RETIRE_SUCCESS (sail_xwrite (scalar_cause_set s supervisor w) rd wb) tr.
Proof.
  cbn zeta. intros Hpriv HS.
  destruct (sail_rX_bits_runs fallback s rs1) as [trx Hx].
  destruct (scalar_doCSR_cause_csrrw_runs fallback s supervisor rd (sail_xread s rs1)
    (Instances.generic_eq (ST.Regidx rs1) Sail.zreg) Hpriv HS) as [trc Hc].
  exists (trx ++ trc)%list. unfold Sail.execute_CSRReg.
  eapply sail_run_bind; eassumption.
Qed.

Local Lemma scalar_cause_csrrw_xwrite_lookup s supervisor rd wb :
  scalar_cause_lookup (sail_xwrite s rd wb) supervisor = scalar_cause_lookup s supervisor.
Proof.
  unfold scalar_cause_lookup.
  apply (sail_xwrite_lookup_other s rd wb (ST.R_bitvector_64 (scalar_cause_reg supervisor))).
  intros x Hx.
  apply register_bitvector_64_beq_false.
  pose proof (sail_xreg_ordinal_range rd x Hx) as Hrange.
  destruct supervisor.
  - change (76 <> ST.num_of_register_bitvector_64 x). lia.
  - change (53 <> ST.num_of_register_bitvector_64 x). lia.
Qed.

Local Lemma scalar_cause_rd_zero rd :
  Instances.generic_eq (ST.Regidx rd) Sail.zreg = bool_decide (bv_unsigned rd = 0).
Proof.
  unfold Instances.generic_eq. apply bool_decide_ext.
  assert (Hzreg : Sail.zreg = ST.Regidx (Z_to_bv 5 0)).
  { unfold Sail.zreg. f_equal; apply bv_eq; reflexivity. }
  rewrite Hzreg. split.
  - intro Heq. injection Heq as Heq. now rewrite Heq.
  - intro Hz. f_equal. apply bv_eq. exact Hz.
Qed.

Theorem scalar_execute_cause_csrrw_agrees fallback s cs cs' supervisor rs1 rd v :
  R_scalar_cause cs s supervisor ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (supervisor = true -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  sail_xread s rs1 = v ->
  csr_write cs PrivM (scalar_cause_addr supervisor) v = Some cs' ->
  exists s' tr,
    sail_run (with_registers fallback)
      (Sail.execute_CSRReg (scalar_cause_addr supervisor) (ST.Regidx rs1) (ST.Regidx rd) ST.CSRRW)
      s Sail.RETIRE_SUCCESS s' tr /\
    R_scalar_cause cs' s' supervisor /\
    sail_xread s' rd = (if bool_decide (bv_unsigned rd = 0)
      then Z_to_bv 64 0 else scalar_cause_get cs supervisor).
Proof.
  intros Hrel Hpriv HS Hsrc Hwrite.
  destruct (scalar_execute_cause_csrrw_runs fallback s supervisor rs1 rd Hpriv HS) as [tr Hrun].
  eexists. exists tr. split; [exact Hrun |]. split.
  - unfold R_scalar_cause in Hrel |- *.
    rewrite scalar_cause_csrrw_xwrite_lookup.
    pose proof (scalar_source_cause_write_value cs cs' supervisor v Hwrite) as Hvalue.
    rewrite Hvalue. unfold scalar_cause_lookup at 1. unfold scalar_cause_set.
    rewrite register_lookup_set_same, Hsrc, Hrel. reflexivity.
  - rewrite sail_xread_write_same, scalar_cause_rd_zero.
    unfold R_scalar_cause in Hrel. rewrite Hrel.
    destruct (Z.eq_dec (bv_unsigned rd) 0) as [Hrd | Hrd].
    + now rewrite !bool_decide_true by exact Hrd.
    + now rewrite !bool_decide_false by exact Hrd.
Qed.

(** * Generated CSRRW to mscratch and the architectural writeback relation *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Instances Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge
  XRegBridge HartStateEquiv MachineRegisterEquiv FenceEquiv
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  ScalarAccessLoadState CsrEquiv_PlainRw.

Import ListNotations.
Open Scope Z_scope.

Local Instance scalar_mscratch_regidx_eq_dec : EqDecision ST.regidx := ST.Decidable_eq_regidx.

Lemma R_hart_mscratch_write h s value cs' :
  R_hart h s ->
  csr_write (hart_csr h) PrivM plain_mscratch_addr value = Some cs' ->
  R_hart (set_csr h cs') (write_mscratch_state s value).
Proof.
  intros Hrel Hwrite.
  destruct Hrel as [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  pose proof (R_machine_extra_csrs_mscratch_write _ _ _ _ Hextra Hwrite) as Hextra'.
  inversion Hwrite; subst cs'.
  constructor.
  - unfold R_pc, sail_pc, write_mscratch_state in *. rewrite register_lookup_set_other by reflexivity.
    exact Hpc.
  - exact (R_xregs_write_mscratch_state h s value Hx).
  - unfold R_privilege, write_mscratch_state in *. rewrite register_lookup_set_other by reflexivity.
    exact Hpriv.
  - destruct Hmc. constructor; unfold write_mscratch_state;
      rewrite register_lookup_set_other by reflexivity; assumption.
  - destruct Hsc. constructor; unfold write_mscratch_state;
      rewrite register_lookup_set_other by reflexivity; assumption.
  - exact Hextra'.
  - destruct Hcnt. constructor; unfold write_mscratch_state;
      rewrite register_lookup_set_other by reflexivity; assumption.
  - unfold R_counter_inhibit, write_mscratch_state in *.
    rewrite register_lookup_set_other by reflexivity. exact Hci.
  - intro r. unfold sail_fread, write_mscratch_state.
    rewrite register_lookup_set_other; [apply Hfr|].
    unfold plain_mscratch_reg. apply CsrEquiv_PlainRw.register_bitvector_64_beq_false.
    rewrite mscratch_num_eq. pose proof (sail_freg_num_range r). lia.
  - unfold R_fcsr, write_mscratch_state in *. rewrite register_lookup_set_other by reflexivity.
    exact Hfcsr.
  - destruct Hpmp as [Hcfg Haddr]. constructor; intro i.
    + unfold sail_pmpcfg_at, write_mscratch_state. rewrite register_lookup_set_other by reflexivity.
      exact (Hcfg i).
    + unfold sail_pmpaddr_at, write_mscratch_state. rewrite register_lookup_set_other by reflexivity.
      exact (Haddr i).
  - unfold R_wait, sail_hart_state, write_mscratch_state in *.
    rewrite register_lookup_set_other by reflexivity. exact Hwait.
  - destruct Hb. constructor; unfold write_mscratch_state;
      try rewrite register_lookup_set_other by reflexivity; assumption.
Qed.

Local Lemma scalar_mscratch_rd_zero rd :
  Instances.generic_eq (ST.Regidx rd) Sail.zreg = bool_decide (bv_unsigned rd = 0).
Proof.
  unfold Instances.generic_eq. apply bool_decide_ext.
  assert (Hzreg : Sail.zreg = ST.Regidx (Z_to_bv 5 0)).
  { unfold Sail.zreg. f_equal; apply bv_eq; reflexivity. }
  rewrite Hzreg. split.
  - intro Heq. injection Heq as Heq. now rewrite Heq.
  - intro Hz. f_equal. apply bv_eq. exact Hz.
Qed.

Definition scalar_csrrw_mscratch_old h (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0 else csr_mscratch (hart_csr h).

Definition scalar_csrrw_mscratch_body h s rs1 rd :=
  sail_xwrite (write_mscratch_state s (read_xreg h rs1)) rd (scalar_csrrw_mscratch_old h rd).

(** The source reads rs1 before issuing its write. In particular overlap
    between rs1 and rd does not change the write value. At rd=x0 the old
    mscratch value is not read. *)
Theorem sail_scalar_csrrw_mscratch_body board mem h s rs1 rd cs' :
  let src := read_xreg h rs1 in
  let old := scalar_csrrw_mscratch_old h rd in
  let body := scalar_csrrw_mscratch_body h s rs1 rd in
  let handle := sail_scalar_physical_effects board in
  R_hart h s ->
  hart_priv h = PrivM ->
  csr_write (hart_csr h) PrivM plain_mscratch_addr src = Some cs' ->
  (exists trace, sail_run handle
    (Sail.execute (ST.CSRReg (plain_mscratch_addr, ST.Regidx rs1, ST.Regidx rd, ST.CSRRW)))
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd old) body /\
  sail_nextpc body = sail_nextpc s.
Proof.
  intros src old body handle Hstate Hmachine Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hstate), Hmachine. reflexivity. }
  destruct (sail_rX_bits_runs reject_effects s rs1) as (t_read & Hread).
  pose proof (R_hart_xregs _ _ Hstate rs1) as Hsrc. change (src = sail_xread s rs1) in Hsrc.
  rewrite <- Hsrc in Hread.
  destruct (doCSR_csrrw_mscratch_machine reject_effects s rd src
    (Instances.generic_eq (ST.Regidx rs1) Sail.zreg) Hpriv) as (t_csr & Hcsr).
  rewrite !scalar_mscratch_rd_zero in Hcsr.
  assert (Hold : ST.register_lookup plain_mscratch_reg s = csr_mscratch (hart_csr h)).
  { exact (R_hart_mscratch _ _ Hstate). }
  assert (Hzero : Sail.zeros' 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
  rewrite Hold, Hzero in Hcsr.
  assert (Hbody : body = if bool_decide (bv_unsigned rd = 0)
    then sail_xwrite (write_mscratch_state s src) rd (Z_to_bv 64 0)
    else sail_xwrite (write_mscratch_state s src) rd (csr_mscratch (hart_csr h))).
  { unfold body, src, scalar_csrrw_mscratch_body, scalar_csrrw_mscratch_old.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hexec : sail_run (with_registers reject_effects)
    (Sail.execute (ST.CSRReg (plain_mscratch_addr, ST.Regidx rs1, ST.Regidx rd, ST.CSRRW)))
    s Sail.RETIRE_SUCCESS body (t_read ++ t_csr)).
  { change (Sail.execute (ST.CSRReg (plain_mscratch_addr, ST.Regidx rs1, ST.Regidx rd, ST.CSRRW))) with
      (Sail.execute_CSRReg plain_mscratch_addr (ST.Regidx rs1) (ST.Regidx rd) ST.CSRRW).
    unfold Sail.execute_CSRReg.
    eapply sail_run_bind; [exact Hread |].
    cbn beta iota zeta. rewrite !scalar_mscratch_rd_zero, Hbody. exact Hcsr. }
  split.
  - exists (t_read ++ t_csr).
    now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - unfold body, scalar_csrrw_mscratch_body. split.
    + apply R_hart_write_xreg. exact (R_hart_mscratch_write _ _ _ _ Hstate Hwrite).
    + rewrite xwrite_preserves_sail_nextpc.
      unfold sail_nextpc, write_mscratch_state. now rewrite register_lookup_set_other by reflexivity.
Qed.

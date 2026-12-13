(** * CSRRS and CSRRC on mscratch, with actual Sail execution and source retirement *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Instances Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge
  XRegBridge HartStateEquiv MachineRegisterEquiv ScalarAccessLoadState
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  CsrEquiv_PlainRw MisaPreservation ScalarAccessMscratchWriteback ScalarAccessMscratchSourceStep.

Import ListNotations.
Open Scope Z_scope.

Local Instance scalar_mscratch_modify_regidx_eq_dec : EqDecision ST.regidx :=
  ST.Decidable_eq_regidx.

Definition scalar_mscratch_modify_source_op (clear : bool) :=
  if clear then CsrRC else CsrRS.

Definition scalar_mscratch_modify_sail_op (clear : bool) :=
  if clear then ST.CSRRC else ST.CSRRS.

Definition scalar_mscratch_modify_value h rs1 clear : word64 :=
  csr_write_val (scalar_mscratch_modify_sail_op clear)
    (csr_mscratch (hart_csr h)) (read_xreg h rs1).

Definition scalar_mscratch_modify_csr h (rs1 : reg_id) clear : option CsrState :=
  if bool_decide (bv_unsigned rs1 = 0) then Some (hart_csr h)
  else csr_write (hart_csr h) PrivM plain_mscratch_addr (scalar_mscratch_modify_value h rs1 clear).

Lemma scalar_mscratch_modify_csr_available h rs1 clear :
  exists cs', scalar_mscratch_modify_csr h rs1 clear = Some cs'.
Proof.
  unfold scalar_mscratch_modify_csr. destruct (bool_decide (bv_unsigned rs1 = 0)).
  - eexists. reflexivity.
  - apply scalar_mscratch_write_available.
Qed.

Lemma scalar_mscratch_modify_csr_frame h rs1 clear cs' :
  scalar_mscratch_modify_csr h rs1 clear = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit (hart_csr h) /\
  csr_mip_sw cs' = csr_mip_sw (hart_csr h) /\
  sstc_enabled cs' = sstc_enabled (hart_csr h).
Proof.
  unfold scalar_mscratch_modify_csr. destruct (bool_decide (bv_unsigned rs1 = 0)).
  - intro H. inversion H. repeat split; reflexivity.
  - intro Hwrite. split.
    + eapply csr_write_mscratch_preserves_mcountinhibit. exact Hwrite.
    + eapply scalar_mscratch_write_preserves_interrupt_csrs. exact Hwrite.
Qed.

Definition scalar_mscratch_modify_sail_body h s (rs1 rd : reg_id) clear : ST.regstate :=
  sail_xwrite
    (if bool_decide (bv_unsigned rs1 = 0) then s
     else write_mscratch_state s (scalar_mscratch_modify_value h rs1 clear))
    rd (csr_mscratch (hart_csr h)).

Local Lemma scalar_mscratch_modify_doCSR fallback s rd src clear zero :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let op := scalar_mscratch_modify_sail_op clear in
  let old := ST.register_lookup plain_mscratch_reg s in
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite (if zero then s else write_mscratch_state s (csr_write_val op old src)) rd old) tr.
Proof.
  intros Hpriv op old. unfold op, old. destruct clear.
  - destruct (doCSR_csrrc_mscratch_machine fallback s rd src zero Hpriv) as (tr & Hrun).
    exists tr. destruct zero; exact Hrun.
  - destruct (doCSR_csrrs_mscratch_machine fallback s rd src zero Hpriv) as (tr & Hrun).
    exists tr. destruct zero; exact Hrun.
Qed.

(** The source register number controls the read-only case. A nonzero source
    register holding zero takes the read/write route. *)
Theorem sail_scalar_mscratch_modify_body board mem h s rs1 rd clear cs' :
  let op := scalar_mscratch_modify_sail_op clear in
  let old := csr_mscratch (hart_csr h) in
  let body := scalar_mscratch_modify_sail_body h s rs1 rd clear in
  R_hart h s ->
  hart_priv h = PrivM ->
  scalar_mscratch_modify_csr h rs1 clear = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (ST.CSRReg (plain_mscratch_addr, ST.Regidx rs1, ST.Regidx rd, op)))
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd old) body /\
  sail_nextpc body = sail_nextpc s.
Proof.
  intros op old body Hrel Hmachine Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  destruct (sail_rX_bits_runs reject_effects s rs1) as (t_read & Hread).
  pose proof (R_hart_xregs _ _ Hrel rs1) as Hsrc. rewrite <- Hsrc in Hread.
  destruct (scalar_mscratch_modify_doCSR reject_effects s rd (read_xreg h rs1) clear
    (bool_decide (bv_unsigned rs1 = 0)) Hpriv) as (t_csr & Hcsr).
  assert (Hzero : Instances.generic_eq (ST.Regidx rs1) Sail.zreg =
    bool_decide (bv_unsigned rs1 = 0)).
  { exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero rs1). }
  assert (Hold : ST.register_lookup plain_mscratch_reg s = old)
    by exact (R_hart_mscratch _ _ Hrel).
  rewrite Hold in Hcsr.
  assert (Hexec : sail_run (with_registers reject_effects)
    (Sail.execute (ST.CSRReg (plain_mscratch_addr, ST.Regidx rs1, ST.Regidx rd, op)))
    s Sail.RETIRE_SUCCESS body (t_read ++ t_csr)).
  { change (Sail.execute (ST.CSRReg (plain_mscratch_addr, ST.Regidx rs1, ST.Regidx rd, op))) with
      (Sail.execute_CSRReg plain_mscratch_addr (ST.Regidx rs1) (ST.Regidx rd) op).
    unfold Sail.execute_CSRReg. eapply sail_run_bind; [exact Hread|].
    change (sail_run (with_registers reject_effects)
      (Sail.doCSR plain_mscratch_addr (read_xreg h rs1) (ST.Regidx rd) op
        (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg)
          (Instances.generic_eq (ST.Regidx rs1) Sail.zreg)))
      s Sail.RETIRE_SUCCESS body t_csr).
    rewrite Hzero.
    exact Hcsr. }
  split.
  - exists (t_read ++ t_csr).
    now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - unfold body, scalar_mscratch_modify_sail_body. split.
    + apply R_hart_write_xreg.
      unfold scalar_mscratch_modify_csr in Hwrite.
      destruct (bool_decide (bv_unsigned rs1 = 0)).
      * inversion Hwrite; subst cs'.
        assert (Hsame : set_csr h (hart_csr h) = h) by (destruct h; reflexivity).
        now rewrite Hsame.
      * exact (R_hart_mscratch_write _ _ _ _ Hrel Hwrite).
    + rewrite xwrite_preserves_sail_nextpc.
      destruct (bool_decide (bv_unsigned rs1 = 0)); [reflexivity|].
      unfold sail_nextpc, write_mscratch_state.
      now rewrite register_lookup_set_other by reflexivity.
Qed.

Local Lemma scalar_mscratch_modify_retire_gates old do_write h next :
  csr_mcountinhibit old = csr_mcountinhibit (hart_csr h) ->
  retire_csr_to old plain_mscratch_addr do_write h next = retire_to h next.
Proof.
  intro Hcount. unfold retire_csr_to, retire_to, bump_counters.
  rewrite Hcount. destruct do_write; reflexivity.
Qed.

Theorem scalar_mscratch_modify_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic rs1 rd clear cs' :
  let op := scalar_mscratch_modify_source_op clear in
  let old := csr_mscratch (hart_csr h) in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_write := write_xreg (set_csr h_read cs') rd old in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) 4) in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_mscratch_modify_csr h rs1 clear = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (I_CSRReg op rd rs1 plain_mscratch_addr)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired.
Proof.
  intros op old h_read h_write retired Hpriv Hwait Hnone Hwrite Hfetch.
  set (do_write := negb (bool_decide (bv_unsigned rs1 = 0))).
  destruct (scalar_mscratch_modify_csr_frame _ _ _ _ Hwrite) as (Hcount & _ & _).
  assert (Hgate : csr_mcountinhibit (hart_csr h) = csr_mcountinhibit (hart_csr h_write)).
  { unfold h_write. rewrite MisaPreservation.write_xreg_preserves_csr.
    symmetry. exact Hcount. }
  assert (Hafter :
    (if do_write then csr_latch_stip_on_stce_disable plain_mscratch_addr mtime (hart_csr h) cs'
     else cs') = cs').
  { destruct do_write; reflexivity. }
  unfold retired.
  rewrite <- (scalar_mscratch_modify_retire_gates (hart_csr h) do_write h_write
    (bv_add_Z (hart_pc h) 4) Hgate).
  unfold h_write.
  replace cs' with (if do_write then
    csr_latch_stip_on_stce_disable plain_mscratch_addr mtime (hart_csr h) cs' else cs')
    at 1 by (first [exact Hafter | symmetry; exact Hafter]).
  eapply StepUsing_CSR with (op := op) (ins := I_CSRReg op rd rs1 plain_mscratch_addr)
    (rd := rd) (src_v := read_xreg h rs1) (do_write := do_write) (old_v := old) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - left. exists rs1. unfold op, scalar_mscratch_modify_source_op.
    destruct clear; repeat split.
  - unfold op, scalar_mscratch_modify_source_op, old.
    destruct clear; rewrite Hpriv; apply csr_read_mscratch_machine.
  - unfold op, scalar_mscratch_modify_source_op, do_write, old.
    unfold scalar_mscratch_modify_csr, scalar_mscratch_modify_value, scalar_mscratch_modify_sail_op
      in Hwrite.
    destruct clear; destruct (bool_decide (bv_unsigned rs1 = 0));
      cbn [negb csr_write_val] in *; try (inversion Hwrite; reflexivity);
      now rewrite Hpriv.
Qed.

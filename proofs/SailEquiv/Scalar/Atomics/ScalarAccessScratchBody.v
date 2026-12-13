(** * Precise source and generated operations at scratch CSRs *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge PCBridge
  ClockBridge ScalarAccessLoadState CsrExecCore CsrComposition CsrEquiv_SupervisorRw
  CsrEquiv_PlainRw CsrEquiv_DecodeMscratch SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  MisaPreservation ScalarAccessMscratchWriteback.
From RocqVMProofs.SailEquiv Require Import ScalarAccessScratch.

Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Theorem scalar_scratch_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic supervisor operand rd immediate op cs' :
  let addr := (scalar_scratch_addr supervisor) in
  let source_insn := scalar_scratch_source_insn supervisor operand rd immediate op in
  let readback := scalar_scratch_old h supervisor rd in
  let next := bv_add_Z (hart_pc h) 4 in
  let h_read := set_icache (set_tlb h tlb) ic in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_scratch_csr h supervisor operand immediate op = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_csr h_read cs') rd readback) next).
Proof.
  intros addr source_insn readback next h_read Hpriv Hwait Hnone Hwrite Hfetch.
  set (old := scalar_scratch_get (hart_csr h) supervisor).
  set (src := scalar_scratch_operand h immediate operand).
  set (do_read := match op with ST.CSRRW => negb (bool_decide (bv_unsigned rd = 0)) | _ => true end).
  set (do_write := scalar_scratch_writes op (bool_decide (bv_unsigned operand = 0))).
  set (returned := if do_read then old else Z_to_bv 64 0).
  assert (Hmask : write_xreg (set_csr h_read cs') rd readback =
    write_xreg (set_csr h_read cs') rd returned).
  { unfold readback, scalar_scratch_old, returned, do_read, write_xreg.
    unfold addr. destruct supervisor, op; destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  rewrite Hmask. set (h_write := write_xreg (set_csr h_read cs') rd returned).
  assert (Hretire : retire_csr_to (hart_csr h) addr do_write h_write next = retire_to h_write next).
  { pose proof (proj1 (scalar_scratch_csr_frame _ _ _ _ _ _ Hwrite)) as Hcount.
    unfold retire_csr_to, retire_to, bump_counters, h_write.
    rewrite MisaPreservation.write_xreg_preserves_csr.
    cbn [set_csr hart_csr]. rewrite <- Hcount.
    unfold addr. destruct do_write, supervisor; reflexivity. }
  assert (Hlatch : (if do_write then csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs'
    else cs') = cs') by (unfold addr; destruct do_write, supervisor; reflexivity).
  rewrite <- Hretire. unfold h_write.
  replace cs' with (if do_write then csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs'
    else cs') at 1 by exact Hlatch.
  eapply StepUsing_CSR with (op := vm_csrop op) (ins := source_insn)
    (rd := rd) (src_v := src) (do_write := do_write) (old_v := returned) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold source_insn, scalar_scratch_source_insn, src, scalar_scratch_operand,
      do_write, scalar_scratch_writes. destruct immediate, op;
      [right | right | right | left | left | left]; exists operand; repeat split.
  - unfold returned, do_read. rewrite Hpriv.
    unfold addr. destruct supervisor, op; destruct (bool_decide (bv_unsigned rd = 0)); reflexivity.
  - unfold do_write, scalar_scratch_writes, returned, do_read, old, src.
    unfold scalar_scratch_csr, scalar_scratch_update, csr_write_val in Hwrite.
    destruct op; destruct (bool_decide (bv_unsigned operand = 0));
      cbn [scalar_scratch_writes vm_csrop negb] in *;
      try (inversion Hwrite; reflexivity); now rewrite Hpriv.
Qed.

Theorem scalar_sail_scratch_body board mem h s supervisor (operand rd : reg_id) immediate op cs' :
  let readback := scalar_scratch_old h supervisor rd in
  let zero := bool_decide (bv_unsigned operand = 0) in
  let changed := if scalar_scratch_writes op zero then
    scalar_scratch_set s supervisor (scalar_scratch_get cs' supervisor) else s in
  let body := sail_xwrite changed rd readback in
  let instruction := CsrEquiv_DecodeMscratch.sail_csr_decoded (scalar_scratch_addr supervisor) operand rd immediate op in
  R_hart h s -> hart_priv h = PrivM ->
  (supervisor = true -> exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  scalar_scratch_csr h supervisor operand immediate op = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd readback) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros readback zero changed body instruction Hrel Hmachine HS Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  pose proof (scalar_scratch_hart_lookup h s supervisor Hrel) as Hold.
  set (src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  assert (Hsrc : src = scalar_scratch_operand h immediate operand).
  { destruct immediate; [reflexivity | symmetry; exact (R_hart_xregs _ _ Hrel operand)]. }
  assert (Hwb : forall st, sail_xwrite st rd (scalar_scratch_get (hart_csr h) supervisor) = sail_xwrite st rd readback).
  { intro st. unfold readback, scalar_scratch_old.
    destruct (bool_decide (bv_unsigned rd = 0)) eqn:Hzero; [|reflexivity].
    apply bool_decide_eq_true in Hzero. apply sail_xreg_none in Hzero.
    unfold sail_xwrite. now rewrite Hzero. }
  pose proof (scalar_scratch_csr_selected _ _ _ _ _ _ Hwrite) as Hselected.
  change (scalar_scratch_get cs' supervisor = if scalar_scratch_writes op zero then
    scalar_scratch_update h supervisor operand immediate op else scalar_scratch_get (hart_csr h) supervisor) in Hselected.
  destruct (scalar_doCSR_scratch_runs reject_effects s supervisor rd src op zero Hpriv HS) as (tdo & Hdo).
  set (generated_old := scalar_scratch_lookup s supervisor).
  set (generated_changed := if scalar_scratch_writes op zero then
    scalar_scratch_set s supervisor (csr_write_val op generated_old src) else s).
  assert (Hbody : sail_xwrite generated_changed rd generated_old = body).
  { unfold body, changed, generated_changed, generated_old. rewrite Hsrc, Hselected, Hold.
    unfold scalar_scratch_update. destruct (scalar_scratch_writes op zero); apply Hwb. }
  change (sail_run (with_registers reject_effects)
    (Sail.doCSR (scalar_scratch_addr supervisor) src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite generated_changed rd generated_old) tdo) in Hdo.
  rewrite Hbody in Hdo.
  assert (Hrun : exists tr, sail_run (with_registers reject_effects) (Sail.execute instruction)
    s Sail.RETIRE_SUCCESS body tr).
  { destruct immediate.
    - assert (Htest : @eq_vec 5 operand (Sail.zeros' 5) = zero).
      { unfold zero. apply Bool.eq_true_iff_eq. rewrite eq_vec_true_iff, bool_decide_eq_true.
        split; [intros ->; reflexivity | intro Hzero; apply bv_eq; exact Hzero]. }
      apply (execute_csr_imm_from_doCSR reject_effects s (scalar_scratch_addr supervisor) operand rd op body tdo).
      rewrite Htest. exact Hdo.
    - assert (Htest : Instances.generic_eq (ST.Regidx operand) Sail.zreg = zero)
        by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero operand).
      apply (execute_csr_reg_from_doCSR reject_effects s (scalar_scratch_addr supervisor) operand rd op body tdo).
      change (sail_run (with_registers reject_effects)
        (Sail.doCSR (scalar_scratch_addr supervisor) (sail_xread s operand) (ST.Regidx rd) op
          (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg)
            (Instances.generic_eq (ST.Regidx operand) Sail.zreg)))
        s Sail.RETIRE_SUCCESS body tdo).
      rewrite Htest. exact Hdo. }
  destruct Hrun as [tr Hrun].
  split.
  - exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - unfold body, changed. split.
    + apply R_hart_write_xreg.
      unfold scalar_scratch_csr in Hwrite. fold zero in Hwrite.
      destruct (scalar_scratch_writes op zero) eqn:Hdo_write.
      * rewrite Hselected. try rewrite Hdo_write.
        exact (scalar_scratch_set_hart_frame _ _ _ _ _ Hrel Hwrite).
      * inversion Hwrite; subst cs'. replace (set_csr h (hart_csr h)) with h by (destruct h; reflexivity).
        exact Hrel.
    + rewrite xwrite_preserves_sail_nextpc. destruct (scalar_scratch_writes op zero); [|reflexivity].
      unfold sail_nextpc, scalar_scratch_set. destruct supervisor;
        rewrite register_lookup_set_other by reflexivity; reflexivity.
Qed.

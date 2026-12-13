(** * Precise source retirement of nonzero-source cause updates *)
From Stdlib Require Import ZArith.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From SailStdpp Require Import Instances.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge PCBridge
  CsrEquiv_DecodeMscratch ScalarAccessCauseWrite SailScalarPhysicalBus MisaPreservation.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardCauseWrite ScalarAccessCauseModify.

Open Scope Z_scope.

Definition scalar_cause_modify_source_op clear := if clear : bool then CsrRC else CsrRS.

Definition scalar_cause_modify_source_insn supervisor operand rd immediate clear : Instr :=
  let addr := scalar_cause_addr supervisor in
  let op := scalar_cause_modify_source_op clear in
  if immediate : bool then I_CSRImm op rd operand addr else I_CSRReg op rd operand addr.

Lemma scalar_cause_modify_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic supervisor operand rd immediate clear cs' :
  let addr := scalar_cause_addr supervisor in
  let h_read := set_icache (set_tlb h tlb) ic in
  let old := scalar_cause_get (hart_csr h) supervisor in
  let h_write := write_xreg (set_csr h_read cs') rd (scalar_csrrw_cause_old h supervisor rd) in
  let next := bv_add_Z (hart_pc h) 4 in
  bv_unsigned operand <> 0 -> hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  csr_write (hart_csr h) PrivM addr
    (scalar_cause_modify_value old (scalar_cause_modify_operand h immediate operand) clear) = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw
    (Some (scalar_cause_modify_source_insn supervisor operand rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to h_write next).
Proof.
  intros addr h_read old masked_write next Hnonzero Hpriv Hwait Hnone Hwrite Hfetch.
  set (h_write := write_xreg (set_csr h_read cs') rd old).
  assert (Hmask : masked_write = h_write).
  { unfold masked_write, h_write, scalar_csrrw_cause_old, old, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  rewrite Hmask.
  assert (Hretire : retire_csr_to (hart_csr h) addr true h_write next = retire_to h_write next).
  { pose proof (proj1 (ScalarAccessBoardCauseWrite.scalar_cause_csr_frame _ _ _ _ Hwrite)) as Hcount.
    unfold retire_csr_to, retire_to, bump_counters, h_write.
    rewrite MisaPreservation.write_xreg_preserves_csr.
    cbn [set_csr hart_csr]. rewrite <- Hcount.
    unfold addr. destruct supervisor; reflexivity. }
  assert (Hlatch : csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs' = cs').
  { unfold addr. destruct supervisor; reflexivity. }
  rewrite <- Hretire. unfold h_write. rewrite <- Hlatch.
  assert (Hzero : bool_decide (bv_unsigned operand = 0) = false) by now apply bool_decide_eq_false_2.
  eapply StepUsing_CSR with (op := scalar_cause_modify_source_op clear)
    (ins := scalar_cause_modify_source_insn supervisor operand rd immediate clear)
    (rd := rd) (src_v := scalar_cause_modify_operand h immediate operand) (do_write := true)
    (old_v := old) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold scalar_cause_modify_source_insn, scalar_cause_modify_operand, scalar_cause_modify_source_op.
    destruct immediate, clear; [right | right | left | left];
      exists operand; repeat split; now rewrite Hzero.
  - unfold scalar_cause_modify_source_op, old.
    destruct clear; rewrite Hpriv; apply ScalarAccessBoardCauseWrite.scalar_read_cause_machine.
  - unfold scalar_cause_modify_source_op, scalar_cause_modify_value in *.
    destruct clear; now rewrite Hpriv.
Qed.

Lemma scalar_cause_modify_masked_body board mem h s supervisor (operand rd : reg_id) immediate clear cs' :
  let op := scalar_cause_modify_op clear in
  let addr := scalar_cause_addr supervisor in
  let old := scalar_cause_get (hart_csr h) supervisor in
  let writeback := scalar_csrrw_cause_old h supervisor rd in
  let body := sail_xwrite (scalar_cause_set s supervisor (scalar_cause_get cs' supervisor)) rd writeback in
  let instruction := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate op in
  let update := scalar_cause_modify_value old (scalar_cause_modify_operand h immediate operand) clear in
  bv_unsigned operand <> 0 ->
  R_hart h s -> hart_priv h = PrivM ->
  (supervisor = true -> exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  csr_write (hart_csr h) PrivM addr update = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd writeback) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros op addr old writeback body instruction update Hnonzero Hrel Hpriv HS Hwrite.
  assert (Hsail : forall st, sail_xwrite st rd writeback = sail_xwrite st rd old).
  { intro st. unfold writeback, scalar_csrrw_cause_old.
    destruct (bool_decide (bv_unsigned rd = 0)) eqn:Hzero; [|reflexivity].
    apply bool_decide_eq_true in Hzero. apply sail_xreg_none in Hzero.
    unfold sail_xwrite. now rewrite Hzero. }
  assert (Hsource : write_xreg (set_csr h cs') rd writeback = write_xreg (set_csr h cs') rd old).
  { unfold writeback, scalar_csrrw_cause_old, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  unfold body. rewrite Hsail, Hsource.
  exact (scalar_cause_modify_nonzero_body board mem h s supervisor operand rd immediate clear cs'
    Hnonzero Hrel Hpriv HS Hwrite).
Qed.

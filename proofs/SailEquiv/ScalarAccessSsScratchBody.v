(** * The sscratch specialization of shared scratch CSR execution *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge PCBridge
  ClockBridge ScalarAccessLoadState CsrExecCore CsrComposition CsrEquiv_SupervisorRw
  CsrEquiv_PlainRw CsrEquiv_DecodeMscratch SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  MisaPreservation ScalarAccessMscratchWriteback.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSsScratch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessScratchBody.

Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Theorem scalar_sscratch_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic operand rd immediate op cs' :
  let addr := plain_sscratch_addr in
  let source_insn := scalar_sscratch_source_insn operand rd immediate op in
  let readback := scalar_sscratch_old h rd in
  let next := bv_add_Z (hart_pc h) 4 in
  let h_read := set_icache (set_tlb h tlb) ic in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_sscratch_csr h operand immediate op = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_csr h_read cs') rd readback) next).
Proof.
  exact (scalar_scratch_source_retires cfg irqs mtime h txns raw tlb ic true operand rd immediate op cs').
Qed.

Theorem scalar_sail_sscratch_body board mem h s (operand rd : reg_id) immediate op cs' :
  let readback := scalar_sscratch_old h rd in
  let zero := bool_decide (bv_unsigned operand = 0) in
  let changed := if scalar_sscratch_writes op zero then
    ST.register_set plain_sscratch_reg (csr_sscratch cs') s else s in
  let body := sail_xwrite changed rd readback in
  let instruction := CsrEquiv_DecodeMscratch.sail_csr_decoded plain_sscratch_addr operand rd immediate op in
  R_hart h s -> hart_priv h = PrivM ->
  (exists tr, sail_run (with_registers reject_effects) (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  scalar_sscratch_csr h operand immediate op = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd readback) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  cbn zeta. intros Hrel Hpriv HS Hwrite.
  exact (scalar_sail_scratch_body board mem h s true operand rd immediate op cs' Hrel Hpriv (fun _ => HS) Hwrite).
Qed.

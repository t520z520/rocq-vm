(** * The sscratch specialization of the shared scratch CSR model *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge PCBridge
  ClockBridge FenceEquiv ScalarAccessLoadState CsrExecCore CsrComposition CsrEquiv_SupervisorRw
  CsrEquiv_PlainRw CsrEquiv_DecodeMscratch MachineRegisterEquiv FloatEquiv_Freg
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition Sv39EquivPmpScan MisaPreservation
  ScalarAccessMscratchWriteback.

From RocqVMProofs.SailEquiv Require Import ScalarAccessScratch.

Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_sscratch_operand h immediate operand :=
  if immediate : bool then zext64 operand else read_xreg h operand.

Definition scalar_sscratch_writes (op : ST.csrop) (zero : bool) : bool :=
  match op with ST.CSRRW => true | _ => negb zero end.

Definition scalar_sscratch_source_insn operand rd immediate op : Instr :=
  if immediate : bool then I_CSRImm (vm_csrop op) rd operand plain_sscratch_addr
  else I_CSRReg (vm_csrop op) rd operand plain_sscratch_addr.

Definition scalar_sscratch_update h operand immediate op : word64 :=
  csr_write_val op (csr_sscratch (hart_csr h)) (scalar_sscratch_operand h immediate operand).

Definition scalar_sscratch_csr h operand immediate op : option CsrState :=
  if scalar_sscratch_writes op (bool_decide (bv_unsigned operand = 0))
  then csr_write (hart_csr h) PrivM plain_sscratch_addr (scalar_sscratch_update h operand immediate op)
  else Some (hart_csr h).

Definition scalar_sscratch_old h (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0 else csr_sscratch (hart_csr h).

Lemma scalar_sscratch_csr_available h operand immediate op :
  exists cs', scalar_sscratch_csr h operand immediate op = Some cs'.
Proof.
  exact (scalar_scratch_csr_available h true operand immediate op).
Qed.

Lemma scalar_sscratch_csr_frame h operand immediate op cs' :
  scalar_sscratch_csr h operand immediate op = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit (hart_csr h) /\
  csr_mip_sw cs' = csr_mip_sw (hart_csr h) /\ sstc_enabled cs' = sstc_enabled (hart_csr h).
Proof.
  exact (scalar_scratch_csr_frame h true operand immediate op cs').
Qed.

Lemma scalar_sscratch_csr_selected h operand immediate op cs' :
  scalar_sscratch_csr h operand immediate op = Some cs' ->
  csr_sscratch cs' = if scalar_sscratch_writes op (bool_decide (bv_unsigned operand = 0)) then
    scalar_sscratch_update h operand immediate op else csr_sscratch (hart_csr h).
Proof.
  exact (scalar_scratch_csr_selected h true operand immediate op cs').
Qed.

Theorem scalar_doCSR_sscratch_runs fallback s rd src op zero :
  let old := ST.register_lookup plain_sscratch_reg s in
  let next := if scalar_sscratch_writes op zero then
    ST.register_set plain_sscratch_reg (csr_write_val op old src) s else s in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (exists tr, sail_run (with_registers fallback) (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR plain_sscratch_addr src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite next rd old) tr.
Proof.
  cbn zeta. intros Hpriv HS.
  exact (scalar_doCSR_scratch_runs fallback s true rd src op zero Hpriv (fun _ => HS)).
Qed.

Local Lemma scalar_sscratch_set_hart_frame h s v cs' :
  R_hart h s -> csr_write (hart_csr h) PrivM plain_sscratch_addr v = Some cs' ->
  R_hart (set_csr h cs') (ST.register_set plain_sscratch_reg v s).
Proof.
  exact (scalar_scratch_set_hart_frame h s true v cs').
Qed.

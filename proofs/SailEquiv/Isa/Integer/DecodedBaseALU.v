From Stdlib Require Import List ZArith.
From stdpp Require Import base decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart IntArith FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge PCBridge
  ExecEquiv_OpImm ExecEquiv_Op ExecEquiv_ShiftImm SeqMacro StoreBuffer.

Import ListNotations.

(* A common decoded fragment. Relating the decoders' outputs to these
   cases is deliberately a separate obligation from executing the cases. *)
Inductive BaseALU :=
| BaseImm (op : ST.iop) (imm : bv 12) (rs : reg_id)
| BaseReg (op : ST.rop) (rs1 rs2 : reg_id)
| BaseRegW (op : ST.ropw) (rs1 rs2 : reg_id)
| BaseShift (op : ST.sop) (amount : bv 6) (rs : reg_id)
| BaseShiftW (op : ST.sopw) (amount : bv 5) (rs : reg_id)
| BaseAddIW (imm : bv 12) (rs : reg_id).

Definition vm_base_alu (c : BaseALU) (rd : reg_id) : Instr :=
  match c with
  | BaseImm op k rs => I_OpImm (vm_iop op) rd rs (sext64 k)
  | BaseReg op rs1 rs2 => I_Op (vm_rop op) rd rs1 rs2
  | BaseRegW op rs1 rs2 => I_Op32 (vm_ropw op) rd rs1 rs2
  | BaseShift op k rs => I_OpImm (vm_sop op) rd rs (zext64 k)
  | BaseShiftW op k rs => I_OpImm32 (vm_sopw op) rd rs (zext64 k)
  | BaseAddIW k rs => I_OpImm32 Alu32ADD rd rs (sext64 k)
  end.

Definition sail_base_alu (c : BaseALU) (rd : reg_id) : ST.instruction :=
  let d := ST.Regidx rd in
  match c with
  | BaseImm op k rs => ST.ITYPE (k, ST.Regidx rs, d, op)
  | BaseReg op rs1 rs2 => ST.RTYPE (ST.Regidx rs2, ST.Regidx rs1, d, op)
  | BaseRegW op rs1 rs2 => ST.RTYPEW (ST.Regidx rs2, ST.Regidx rs1, d, op)
  | BaseShift op k rs => ST.SHIFTIOP (k, ST.Regidx rs, d, op)
  | BaseShiftW op k rs => ST.SHIFTIWOP (k, ST.Regidx rs, d, op)
  | BaseAddIW k rs => ST.ADDIW (k, ST.Regidx rs, d)
  end.

Definition base_alu_value (c : BaseALU) (h : HartState) : word64 :=
  match c with
  | BaseImm op k rs => eval_alu64 (vm_iop op) (read_xreg h rs) (sext64 k)
  | BaseReg op rs1 rs2 => eval_alu64 (vm_rop op) (read_xreg h rs1) (read_xreg h rs2)
  | BaseRegW op rs1 rs2 => eval_alu32 (vm_ropw op) (read_xreg h rs1) (read_xreg h rs2)
  | BaseShift op k rs => eval_alu64 (vm_sop op) (read_xreg h rs) (zext64 k)
  | BaseShiftW op k rs => eval_alu32 (vm_sopw op) (read_xreg h rs) (zext64 k)
  | BaseAddIW k rs => eval_alu32 Alu32ADD (read_xreg h rs) (sext64 k)
  end.

Lemma execute_base_alu_body fallback c h s rd :
  R_xregs h s ->
  exists tr, sail_run (with_registers fallback) (Sail.execute (sail_base_alu c rd))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (base_alu_value c h)) tr.
Proof.
  intro HR. destruct c.
  - destruct (execute_opimm_agrees fallback h s imm rs rd op HR) as [tr [H _]]. now exists tr.
  - destruct (execute_op_agrees fallback h s rs1 rs2 rd op HR) as [tr [H _]]. now exists tr.
  - destruct (execute_op32_agrees fallback h s rs1 rs2 rd op HR) as [tr [H _]]. now exists tr.
  - destruct (execute_shiftimm_agrees fallback h s amount rs rd op HR) as [tr [H _]]. now exists tr.
  - destruct (execute_shiftimm32_agrees fallback h s amount rs rd op HR) as [tr [H _]]. now exists tr.
  - destruct (execute_addiw_agrees fallback h s imm rs rd HR) as [tr [H _]]. now exists tr.
Qed.

Definition retire_base_alu h c rd tlb ic len :=
  retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (base_alu_value c h))
    (bv_add_Z (hart_pc h) len).

Lemma hart_base_alu_step `{FloatOps} cfg irqs mtime h c rd txns len raw tlb ic :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (vm_base_alu c rd)) tlb ic) ->
  hart_step cfg irqs mtime h (HBus txns) (retire_base_alu h c rd tlb ic len).
Proof.
  intros Hw Hi Hfetch. unfold retire_base_alu.
  eapply Step_IntALU; [exact Hw | exact Hi | exact Hfetch |].
  destruct c; cbn [vm_base_alu base_alu_value].
  - left. do 3 eexists. now split.
  - right; left. do 3 eexists. now split.
  - right; right; right; left. do 3 eexists. now split.
  - left. do 3 eexists. now split.
  - right; right; left. do 3 eexists. now split.
  - right; right; left. do 3 eexists. now split.
Qed.

(* The Sail suffix starts at an already decoded instruction, after the
   fetch code has installed nextPC. It commits PC but does not model the
   try_step retirement/counter epilogue or construct an initial R_hart. *)
Definition base_alu_pc_state h s c rd :=
  let s1 := sail_xwrite s rd (base_alu_value c h) in
  put_sail_pc s1 (sail_nextpc s1).

Theorem decoded_base_alu_hart_and_sail_exact `{FloatOps} cfg irqs mtime fallback h s
    c rd txns len raw tlb ic base size ram :
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (vm_base_alu c rd)) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  let h' := retire_base_alu h c rd tlb ic len in
  let s' := base_alu_pc_state h s c rd in
  exists tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.execute (sail_base_alu c rd)) (fun _ => Sail.tick_pc tt))
      s tt s' tr /\
    R_pc h' s' /\ R_xregs h' s'.
Proof.
  intros HR Hnext Hempty Hw Hi Hfetch Hbus h' s'.
  pose proof (hart_base_alu_step cfg irqs mtime h c rd txns len raw tlb ic Hw Hi Hfetch)
    as Hstep.
  assert (Hbuf : hart_sbuf h' = []).
  { unfold h', retire_base_alu, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hempty. }
  assert (Hmacro : hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram).
  { replace h' with (set_sbuf h' []) at 1.
    2: { destruct h'; cbn in Hbuf; now subst. }
    replace txns with (hart_event_txns (HBus txns) ++ map drain_txn (hart_sbuf h'))
      by now rewrite Hbuf, app_nil_r.
    eapply SeqMacro with (b1 := ram); eauto using BoundaryBus.
    rewrite Hbuf. constructor. }
  destruct (execute_base_alu_body fallback c h s rd HR) as [tr Hrun].
  set (s1 := sail_xwrite s rd (base_alu_value c h)) in *.
  assert (Hx : R_xregs (write_xreg h rd (base_alu_value c h)) s1).
  { now apply R_xregs_write. }
  assert (Hfall : sail_nextpc s1 = bv_add_Z (hart_pc h) len).
  { unfold s1. now rewrite xwrite_preserves_sail_nextpc. }
  destruct (sail_tick_pc_runs fallback s1) as [tr2 Htick].
  unfold s', base_alu_pc_state. fold s1.
  exists (tr ++ tr2). split; [exact Hmacro |].
  split; [eapply sail_run_bind; eassumption |].
  split.
  - unfold R_pc. rewrite sail_pc_put_pc, Hfall. reflexivity.
  - intro r. rewrite pc_write_preserves_xread, <- (Hx r).
    unfold h', retire_base_alu, read_xreg, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity.
Qed.

Theorem decoded_base_alu_hart_and_sail `{FloatOps} cfg irqs mtime fallback h s
    c rd txns len raw tlb ic base size ram :
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (vm_base_alu c rd)) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  let h' := retire_base_alu h c rd tlb ic len in
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.execute (sail_base_alu c rd)) (fun _ => Sail.tick_pc tt))
      s tt s' tr /\
    R_pc h' s' /\ R_xregs h' s'.
Proof.
  intros HR Hnext Hempty Hw Hi Hfetch Hbus h'.
  exists (base_alu_pc_state h s c rd).
  exact (decoded_base_alu_hart_and_sail_exact cfg irqs mtime fallback h s
    c rd txns len raw tlb ic base size ram HR Hnext Hempty Hw Hi Hfetch Hbus).
Qed.

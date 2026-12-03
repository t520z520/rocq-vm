From Stdlib Require Import List ZArith.
From stdpp Require Import base decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart IntArith FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge PCBridge
  ExecEquiv_Op MulEquiv_Op SeqMacro StoreBuffer.

Import ListNotations.
Open Scope Z_scope.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

(* A decoded M-extension fragment.  `DMul` carries the VM operation as an
   explicit witness, together with the Sail `mul_op`; the well-formedness
   predicate below is exactly the symbolic bridge proved in MulEquiv_Op. *)
Inductive DecodedMul :=
| DMul (op : MulDivOp) (m : ST.mul_op) (rs1 rs2 : reg_id)
| DMulW (rs1 rs2 : reg_id).

Definition mul_decoded_ok (c : DecodedMul) : Prop :=
  match c with
  | DMul op m _ _ => vm_mulop m = Some op
  | DMulW _ _ => True
  end.

Definition vm_mul_instr (c : DecodedMul) (rd : reg_id) : Instr :=
  match c with
  | DMul op _ rs1 rs2 => I_MulDiv op rd rs1 rs2
  | DMulW rs1 rs2 => I_MulDiv32 Md32MUL rd rs1 rs2
  end.

Definition sail_mul (c : DecodedMul) (rd : reg_id) : ST.instruction :=
  let d := ST.Regidx rd in
  match c with
  | DMul _ m rs1 rs2 => ST.MUL (ST.Regidx rs2, ST.Regidx rs1, d, m)
  | DMulW rs1 rs2 => ST.MULW (ST.Regidx rs2, ST.Regidx rs1, d)
  end.

Definition mul_value (c : DecodedMul) (h : HartState) : word64 :=
  match c with
  | DMul op _ rs1 rs2 => eval_muldiv64 op (read_xreg h rs1) (read_xreg h rs2)
  | DMulW rs1 rs2 => eval_muldiv32 Md32MUL (read_xreg h rs1) (read_xreg h rs2)
  end.

Lemma execute_mul_body fallback c h s rd :
  R_xregs h s ->
  mul_decoded_ok c ->
  exists tr, sail_run (with_registers fallback) (Sail.execute (sail_mul c rd))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (mul_value c h)) tr.
Proof.
  intros HR Hok. destruct c.
  - cbn [mul_decoded_ok] in Hok.
    destruct (execute_mul_agrees fallback h s rs1 rs2 rd m op HR Hok)
      as [tr [H _]]. now exists tr.
  - destruct (execute_mulw_agrees fallback h s rs1 rs2 rd HR)
      as [tr [H _]]. now exists tr.
Qed.

Definition retire_mul h c rd tlb ic len :=
  retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (mul_value c h))
    (bv_add_Z (hart_pc h) len).

Lemma hart_mul_step `{FloatOps} cfg irqs mtime h c rd txns len raw tlb ic :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (vm_mul_instr c rd)) tlb ic) ->
  hart_step cfg irqs mtime h (HBus txns) (retire_mul h c rd tlb ic len).
Proof.
  intros Hw Hi Hfetch. unfold retire_mul.
  eapply Step_IntALU; [exact Hw | exact Hi | exact Hfetch |].
  destruct c; cbn [vm_mul_instr mul_value].
  - right; right; right; right; left.
    do 3 eexists. now split.
  - right; right; right; right; right; left.
    do 3 eexists. now split.
Qed.

Definition mul_pc_state h s c rd :=
  let s1 := sail_xwrite s rd (mul_value c h) in
  put_sail_pc s1 (sail_nextpc s1).

Theorem decoded_mul_hart_and_sail_exact `{FloatOps} cfg irqs mtime fallback h s
    c rd txns len raw tlb ic base size ram :
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (vm_mul_instr c rd)) tlb ic) ->
  mul_decoded_ok c ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  let h' := retire_mul h c rd tlb ic len in
  let s' := mul_pc_state h s c rd in
  exists tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.execute (sail_mul c rd)) (fun _ => Sail.tick_pc tt))
      s tt s' tr /\
    R_pc h' s' /\ R_xregs h' s'.
Proof.
  intros HR Hnext Hempty Hw Hi Hfetch Hok Hbus h' s'.
  pose proof (hart_mul_step cfg irqs mtime h c rd txns len raw tlb ic Hw Hi Hfetch)
    as Hstep.
  assert (Hbuf : hart_sbuf h' = []).
  { unfold h', retire_mul, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hempty. }
  assert (Hmacro : hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram).
  { replace h' with (set_sbuf h' []) at 1.
    2: { destruct h'; cbn in Hbuf; now subst. }
    replace txns with (hart_event_txns (HBus txns) ++ map drain_txn (hart_sbuf h'))
      by now rewrite Hbuf, app_nil_r.
    eapply SeqMacro with (b1 := ram); eauto using BoundaryBus.
    rewrite Hbuf. constructor. }
  destruct (execute_mul_body fallback c h s rd HR Hok) as [tr Hrun].
  set (s1 := sail_xwrite s rd (mul_value c h)) in *.
  assert (Hx : R_xregs (write_xreg h rd (mul_value c h)) s1).
  { now apply R_xregs_write. }
  assert (Hfall : sail_nextpc s1 = bv_add_Z (hart_pc h) len).
  { unfold s1. now rewrite xwrite_preserves_sail_nextpc. }
  destruct (sail_tick_pc_runs fallback s1) as [tr2 Htick].
  unfold s', mul_pc_state. fold s1.
  exists (tr ++ tr2). split; [exact Hmacro |].
  split; [eapply sail_run_bind; eassumption |].
  split.
  - unfold R_pc. rewrite sail_pc_put_pc, Hfall. reflexivity.
  - intro r. rewrite pc_write_preserves_xread, <- (Hx r).
    unfold h', retire_mul, read_xreg, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity.
Qed.

Theorem decoded_mul_hart_and_sail `{FloatOps} cfg irqs mtime fallback h s
    c rd txns len raw tlb ic base size ram :
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (vm_mul_instr c rd)) tlb ic) ->
  mul_decoded_ok c ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  let h' := retire_mul h c rd tlb ic len in
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.execute (sail_mul c rd)) (fun _ => Sail.tick_pc tt))
      s tt s' tr /\
    R_pc h' s' /\ R_xregs h' s'.
Proof.
  intros HR Hnext Hempty Hw Hi Hfetch Hok Hbus h'.
  exists (mul_pc_state h s c rd).
  exact (decoded_mul_hart_and_sail_exact cfg irqs mtime fallback h s
    c rd txns len raw tlb ic base size ram HR Hnext Hempty Hw Hi Hfetch Hok Hbus).
Qed.

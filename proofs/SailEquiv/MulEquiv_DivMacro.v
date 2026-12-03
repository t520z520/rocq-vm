From Stdlib Require Import List ZArith.
From stdpp Require Import base decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart IntArith FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge PCBridge
  MulEquiv_Div MulEquiv_DivW SeqMacro StoreBuffer.

Import ListNotations.
Open Scope Z_scope.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

(* A decoded division fragment, covering both the 64-bit and the W forms. *)
Inductive DecodedDiv :=
| DDiv (is_unsigned : bool) (rs1 rs2 : reg_id)
| DDivW (is_unsigned : bool) (rs1 rs2 : reg_id)
| DRem (is_unsigned : bool) (rs1 rs2 : reg_id)
| DRemW (is_unsigned : bool) (rs1 rs2 : reg_id).

Definition vm_div_instr (c : DecodedDiv) (rd : reg_id) : Instr :=
  match c with
  | DDiv u rs1 rs2 => I_MulDiv (if u then MdDIVU else MdDIV) rd rs1 rs2
  | DDivW u rs1 rs2 => I_MulDiv32 (if u then Md32DIVU else Md32DIV) rd rs1 rs2
  | DRem u rs1 rs2 => I_MulDiv (if u then MdREMU else MdREM) rd rs1 rs2
  | DRemW u rs1 rs2 => I_MulDiv32 (if u then Md32REMU else Md32REM) rd rs1 rs2
  end.

Definition sail_div (c : DecodedDiv) (rd : reg_id) : ST.instruction :=
  let d := ST.Regidx rd in
  match c with
  | DDiv u rs1 rs2 => ST.DIV (ST.Regidx rs2, ST.Regidx rs1, d, u)
  | DDivW u rs1 rs2 => ST.DIVW (ST.Regidx rs2, ST.Regidx rs1, d, u)
  | DRem u rs1 rs2 => ST.REM (ST.Regidx rs2, ST.Regidx rs1, d, u)
  | DRemW u rs1 rs2 => ST.REMW (ST.Regidx rs2, ST.Regidx rs1, d, u)
  end.

Definition div_value (c : DecodedDiv) (h : HartState) : word64 :=
  match c with
  | DDiv u rs1 rs2 => eval_muldiv64 (vm_divop u) (read_xreg h rs1) (read_xreg h rs2)
  | DDivW u rs1 rs2 => eval_muldiv32 (vm_divwop u) (read_xreg h rs1) (read_xreg h rs2)
  | DRem u rs1 rs2 => eval_muldiv64 (vm_remop u) (read_xreg h rs1) (read_xreg h rs2)
  | DRemW u rs1 rs2 => eval_muldiv32 (vm_remwop u) (read_xreg h rs1) (read_xreg h rs2)
  end.

Lemma execute_div_body fallback c h s rd :
  R_xregs h s ->
  exists tr, sail_run (with_registers fallback) (Sail.execute (sail_div c rd))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (div_value c h)) tr.
Proof.
  intros HR. destruct c.
  - destruct (execute_div_agrees fallback h s rs1 rs2 rd is_unsigned HR)
      as [tr [H _]]. now exists tr.
  - destruct (execute_divw_agrees fallback h s rs1 rs2 rd is_unsigned HR)
      as [tr [H _]]. now exists tr.
  - destruct (execute_rem_agrees fallback h s rs1 rs2 rd is_unsigned HR)
      as [tr [H _]]. now exists tr.
  - destruct (execute_remw_agrees fallback h s rs1 rs2 rd is_unsigned HR)
      as [tr [H _]]. now exists tr.
Qed.

Definition retire_div h c rd tlb ic len :=
  retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (div_value c h))
    (bv_add_Z (hart_pc h) len).

Lemma hart_div_step `{FloatOps} cfg irqs mtime h c rd txns len raw tlb ic :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (vm_div_instr c rd)) tlb ic) ->
  hart_step cfg irqs mtime h (HBus txns) (retire_div h c rd tlb ic len).
Proof.
  intros Hw Hi Hfetch. unfold retire_div.
  eapply Step_IntALU; [exact Hw | exact Hi | exact Hfetch |].
  destruct c; cbn [vm_div_instr div_value];
    first [ (right; right; right; right; left; do 3 eexists; now split)
          | (right; right; right; right; right; left; do 3 eexists; now split) ].
Qed.

Definition div_pc_state h s c rd :=
  let s1 := sail_xwrite s rd (div_value c h) in
  put_sail_pc s1 (sail_nextpc s1).

Theorem decoded_div_hart_and_sail_exact `{FloatOps} cfg irqs mtime fallback h s
    c rd txns len raw tlb ic base size ram :
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (vm_div_instr c rd)) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  let h' := retire_div h c rd tlb ic len in
  let s' := div_pc_state h s c rd in
  exists tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.execute (sail_div c rd)) (fun _ => Sail.tick_pc tt))
      s tt s' tr /\
    R_pc h' s' /\ R_xregs h' s'.
Proof.
  intros HR Hnext Hempty Hw Hi Hfetch Hbus h' s'.
  pose proof (hart_div_step cfg irqs mtime h c rd txns len raw tlb ic Hw Hi Hfetch)
    as Hstep.
  assert (Hbuf : hart_sbuf h' = []).
  { unfold h', retire_div, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hempty. }
  assert (Hmacro : hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram).
  { replace h' with (set_sbuf h' []) at 1.
    2: { destruct h'; cbn in Hbuf; now subst. }
    replace txns with (hart_event_txns (HBus txns) ++ map drain_txn (hart_sbuf h'))
      by now rewrite Hbuf, app_nil_r.
    eapply SeqMacro with (b1 := ram); eauto using BoundaryBus.
    rewrite Hbuf. constructor. }
  destruct (execute_div_body fallback c h s rd HR) as [tr Hrun].
  set (s1 := sail_xwrite s rd (div_value c h)) in *.
  assert (Hx : R_xregs (write_xreg h rd (div_value c h)) s1).
  { now apply R_xregs_write. }
  assert (Hfall : sail_nextpc s1 = bv_add_Z (hart_pc h) len).
  { unfold s1. now rewrite xwrite_preserves_sail_nextpc. }
  destruct (sail_tick_pc_runs fallback s1) as [tr2 Htick].
  unfold s', div_pc_state. fold s1.
  exists (tr ++ tr2). split; [exact Hmacro |].
  split; [eapply sail_run_bind; eassumption |].
  split.
  - unfold R_pc. rewrite sail_pc_put_pc, Hfall. reflexivity.
  - intro r. rewrite pc_write_preserves_xread, <- (Hx r).
    unfold h', retire_div, read_xreg, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity.
Qed.

Theorem decoded_div_hart_and_sail `{FloatOps} cfg irqs mtime fallback h s
    c rd txns len raw tlb ic base size ram :
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (vm_div_instr c rd)) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  let h' := retire_div h c rd tlb ic len in
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.execute (sail_div c rd)) (fun _ => Sail.tick_pc tt))
      s tt s' tr /\
    R_pc h' s' /\ R_xregs h' s'.
Proof.
  intros HR Hnext Hempty Hw Hi Hfetch Hbus h'.
  exists (div_pc_state h s c rd).
  exact (decoded_div_hart_and_sail_exact cfg irqs mtime fallback h s
    c rd txns len raw tlb ic base size ram HR Hnext Hempty Hw Hi Hfetch Hbus).
Qed.

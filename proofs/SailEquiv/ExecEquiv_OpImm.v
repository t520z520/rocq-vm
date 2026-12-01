From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge.

Open Scope Z_scope.

Definition vm_iop (op : ST.iop) : AluOp :=
  match op with
  | ST.ADDI => AluADD | ST.SLTI => AluSLT | ST.SLTIU => AluSLTU
  | ST.ANDI => AluAND | ST.ORI => AluOR | ST.XORI => AluXOR
  end.

Definition eval_sail_iop (op : ST.iop) (x : word64) (imm : bv 12) : word64 :=
  let k := @Sail.sign_extend' 12 64 imm in
  match op with
  | ST.ADDI => @add_vec 64 x k
  | ST.SLTI => @Sail.zero_extend' 1 64 (Sail.bool_to_bit (@Sail.zopz0zI_s 64 x k))
  | ST.SLTIU => @Sail.zero_extend' 1 64 (Sail.bool_to_bit (@Sail.zopz0zI_u 64 x k))
  | ST.ANDI => @and_vec 64 x k
  | ST.ORI => @or_vec 64 x k
  | ST.XORI => @xor_vec 64 x k
  end.

Lemma ltb_decide a b : (a <? b) = bool_decide (a < b).
Proof.
  destruct (a <? b) eqn:H.
  - apply Z.ltb_lt in H. now rewrite bool_decide_true.
  - apply Z.ltb_ge in H. rewrite bool_decide_false; lia.
Qed.

Lemma sail_bool_xlen b :
  @Sail.zero_extend' 1 64 (Sail.bool_to_bit b) = bool_to_bv 64 b.
Proof. destruct b; apply bv_eq; reflexivity. Qed.

Lemma eval_iop_agreement op x imm :
  eval_sail_iop op x imm = eval_alu64 (vm_iop op) x (sext64 imm).
Proof.
  destruct op; try reflexivity.
  - change (@Sail.zero_extend' 1 64
      (Sail.bool_to_bit (bv_signed x <? bv_signed (sext64 imm))) =
      bool_to_bv 64 (bool_decide (bv_signed x < bv_signed (sext64 imm)))).
    now rewrite sail_bool_xlen, ltb_decide.
  - cbn [eval_sail_iop]. unfold Sail.zopz0zI_u.
    rewrite (sail_uint_unsigned 64 x),
      (sail_uint_unsigned 64 (@Sail.sign_extend' 12 64 imm)).
    now rewrite sail_bool_xlen, ltb_decide.
Qed.

Local Lemma sail_itype_shape imm (rs rd : reg_id) op :
  Sail.execute_ITYPE imm (ST.Regidx rs) (ST.Regidx rd) op =
    ST.Defs.bind
      (ST.Defs.bind (Sail.rX_bits (ST.Regidx rs))
          (fun x => ST.returnM (eval_sail_iop op x imm)))
      (fun v => ST.Defs.bind (Sail.wX_bits (ST.Regidx rd) v)
        (fun _ => ST.returnM Sail.RETIRE_SUCCESS)).
Proof. destruct op; reflexivity. Qed.

(* Execution of the instruction body, after decode and before PC and
   counter accounting. Quantifies over all operands, including x0 and rd=rs. *)
Theorem execute_opimm_agrees fallback h s imm rs rd op :
  R_xregs h s ->
  let v := eval_alu64 (vm_iop op) (read_xreg h rs) (sext64 imm) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_ITYPE imm (ST.Regidx rs) (ST.Regidx rd) op)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v. rewrite sail_itype_shape.
  destruct (sail_rX_bits_runs fallback s rs) as [tr1 Hr].
  assert (Hv : eval_sail_iop op (sail_xread s rs) imm = v).
  { rewrite eval_iop_agreement, <- HR. reflexivity. }
  destruct (sail_wX_bits_runs fallback s rd v) as [tr2 Hw].
  exists ((tr1 ++ nil) ++ (tr2 ++ nil))%list.
  split; [|now apply R_xregs_write].
  eapply sail_run_bind with (v := v) (s1 := s).
  - eapply sail_run_bind; [exact Hr |].
    rewrite <- Hv. constructor.
  - eapply sail_run_bind; [exact Hw | constructor].
Qed.

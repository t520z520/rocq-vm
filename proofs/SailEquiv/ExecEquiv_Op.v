From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From Riscv Require riscv_extras.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge SailWordOps
  ExecEquiv_OpImm.

Open Scope Z_scope.

Definition vm_rop (op : ST.rop) : AluOp :=
  match op with
  | ST.ADD => AluADD | ST.SUB => AluSUB | ST.SLL => AluSLL
  | ST.SLT => AluSLT | ST.SLTU => AluSLTU | ST.XOR => AluXOR
  | ST.SRL => AluSRL | ST.SRA => AluSRA | ST.OR => AluOR | ST.AND => AluAND
  end.

Definition eval_sail_rop (op : ST.rop) (x y : word64) : word64 :=
  let k := @subrange_vec_dec 64 y 5 0 in
  match op with
  | ST.ADD => @add_vec 64 x y
  | ST.SUB => @sub_vec 64 x y
  | ST.SLL => @riscv_extras.shift_bits_left 64 6 x k
  | ST.SLT => @Sail.zero_extend' 1 64 (Sail.bool_to_bit (@Sail.zopz0zI_s 64 x y))
  | ST.SLTU => @Sail.zero_extend' 1 64 (Sail.bool_to_bit (@Sail.zopz0zI_u 64 x y))
  | ST.XOR => @xor_vec 64 x y
  | ST.SRL => @riscv_extras.shift_bits_right 64 6 x k
  | ST.SRA => @Sail.shift_bits_right_arith 6 64 x k
  | ST.OR => @or_vec 64 x y
  | ST.AND => @and_vec 64 x y
  end.

Lemma eval_rop_agreement op x y :
  eval_sail_rop op x y = eval_alu64 (vm_rop op) x y.
Proof.
  destruct op; try reflexivity.
  - cbn [eval_sail_rop vm_rop eval_alu64].
    now rewrite (sail_shift_left 64 6), (sail_low6 64).
  - cbn [eval_sail_rop vm_rop eval_alu64].
    rewrite sail_bool_xlen. unfold Sail.zopz0zI_s. apply f_equal, ltb_decide.
  - cbn [eval_sail_rop vm_rop eval_alu64].
    rewrite sail_bool_xlen. unfold Sail.zopz0zI_u.
    rewrite !(sail_uint_unsigned 64). apply f_equal, ltb_decide.
  - cbn [eval_sail_rop vm_rop eval_alu64].
    now rewrite (sail_shift_right 64 6), (sail_low6 64).
  - cbn [eval_sail_rop vm_rop eval_alu64].
    now rewrite (sail_shift_right_arith 64 6), (sail_low6 64).
Qed.

Local Lemma sail_rtype_shape (rs1 rs2 rd : reg_id) op :
  Sail.execute_RTYPE (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) op =
    ST.Defs.bind
      (ST.Defs.bind (Sail.rX_bits (ST.Regidx rs1)) (fun x =>
        ST.Defs.bind (Sail.rX_bits (ST.Regidx rs2)) (fun y =>
          ST.returnM (eval_sail_rop op x y))))
      (fun v => ST.Defs.bind (Sail.wX_bits (ST.Regidx rd) v)
        (fun _ => ST.returnM Sail.RETIRE_SUCCESS)).
Proof. destruct op; reflexivity. Qed.

Theorem execute_op_agrees fallback h s rs1 rs2 rd op :
  R_xregs h s ->
  let v := eval_alu64 (vm_rop op) (read_xreg h rs1) (read_xreg h rs2) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_RTYPE (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) op)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v. rewrite sail_rtype_shape.
  destruct (sail_rX_bits_runs fallback s rs1) as [tr1 Hr1].
  destruct (sail_rX_bits_runs fallback s rs2) as [tr2 Hr2].
  assert (Hv : eval_sail_rop op (sail_xread s rs1) (sail_xread s rs2) = v).
  { rewrite eval_rop_agreement, <- !HR. reflexivity. }
  destruct (sail_wX_bits_runs fallback s rd v) as [tr3 Hw].
  exists ((tr1 ++ (tr2 ++ nil)) ++ (tr3 ++ nil))%list.
  split; [|now apply R_xregs_write].
  eapply sail_run_bind with (v := v) (s1 := s).
  - eapply sail_run_bind; [exact Hr1 |].
    eapply sail_run_bind; [exact Hr2 |].
    rewrite <- Hv. constructor.
  - eapply sail_run_bind; [exact Hw | constructor].
Qed.

Definition vm_ropw (op : ST.ropw) : Alu32Op :=
  match op with
  | ST.ADDW => Alu32ADD | ST.SUBW => Alu32SUB | ST.SLLW => Alu32SLL
  | ST.SRLW => Alu32SRL | ST.SRAW => Alu32SRA
  end.

Definition eval_sail_ropw (op : ST.ropw) (x y : word64) : word64 :=
  let a := @subrange_vec_dec 64 x 31 0 in
  let b := @subrange_vec_dec 64 y 31 0 in
  let k := @subrange_vec_dec 32 b 4 0 in
  @Sail.sign_extend' 32 64
    (match op with
     | ST.ADDW => @add_vec 32 a b
     | ST.SUBW => @sub_vec 32 a b
     | ST.SLLW => @riscv_extras.shift_bits_left 32 5 a k
     | ST.SRLW => @riscv_extras.shift_bits_right 32 5 a k
     | ST.SRAW => @Sail.shift_bits_right_arith 5 32 a k
     end).

Local Lemma low5_low32 (y : word64) :
  bv_extract 0 5 (bv_extract 0 32 y) = bv_extract 0 5 y.
Proof.
  apply bv_eq. rewrite !bv_extract_0_unsigned, bv_wrap_bv_wrap; [reflexivity|lia].
Qed.

Lemma eval_ropw_agreement op x y :
  eval_sail_ropw op x y = eval_alu32 (vm_ropw op) x y.
Proof.
  unfold eval_sail_ropw. rewrite !(sail_low32 64).
  destruct op; try reflexivity.
  - now rewrite (sail_shift_left 32 5), (sail_low5 32), low5_low32.
  - now rewrite (sail_shift_right 32 5), (sail_low5 32), low5_low32.
  - now rewrite (sail_shift_right_arith 32 5), (sail_low5 32), low5_low32.
Qed.

Theorem execute_op32_agrees fallback h s rs1 rs2 rd op :
  R_xregs h s ->
  let v := eval_alu32 (vm_ropw op) (read_xreg h rs1) (read_xreg h rs2) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_RTYPEW (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) op)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v.
  change (Sail.execute_RTYPEW (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) op)
    with (sail_xbinary rs1 rs2 rd (eval_sail_ropw op)).
  unfold v. rewrite <- eval_ropw_agreement. now apply sail_xbinary_agrees.
Qed.

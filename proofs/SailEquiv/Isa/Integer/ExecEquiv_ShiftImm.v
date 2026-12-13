From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From Riscv Require riscv_extras.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge SailWordOps.

Open Scope Z_scope.

Definition vm_sop (op : ST.sop) : AluOp :=
  match op with ST.SLLI => AluSLL | ST.SRLI => AluSRL | ST.SRAI => AluSRA end.

Definition vm_sopw (op : ST.sopw) : Alu32Op :=
  match op with ST.SLLIW => Alu32SLL | ST.SRLIW => Alu32SRL | ST.SRAIW => Alu32SRA end.

Definition eval_sail_sop op (shamt : bv 6) (x : word64) : word64 :=
  let k := @subrange_vec_dec 6 shamt 5 0 in
  match op with
  | ST.SLLI => @riscv_extras.shift_bits_left 64 6 x k
  | ST.SRLI => @riscv_extras.shift_bits_right 64 6 x k
  | ST.SRAI => @Sail.shift_bits_right_arith 6 64 x k
  end.

Definition eval_sail_sopw op (k : bv 5) (x : word64) : word64 :=
  let a := @subrange_vec_dec 64 x 31 0 in
  @Sail.sign_extend' 32 64
    (match op with
     | ST.SLLIW => @riscv_extras.shift_bits_left 32 5 a k
     | ST.SRLIW => @riscv_extras.shift_bits_right 32 5 a k
     | ST.SRAIW => @Sail.shift_bits_right_arith 5 32 a k
     end).

Local Lemma extract_zero_extend n dst (x : bv n) :
  (n <= dst)%N -> bv_extract 0 n (bv_zero_extend dst x) = x.
Proof.
  intro H. apply bv_eq. rewrite bv_extract_0_unsigned, bv_zero_extend_unsigned by exact H.
  apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma extract_self n (x : bv n) : bv_extract 0 n x = x.
Proof. apply bv_eq. rewrite bv_extract_0_unsigned. apply bv_wrap_small, bv_unsigned_in_range. Qed.

Lemma eval_sop_agreement op shamt x :
  eval_sail_sop op shamt x = eval_alu64 (vm_sop op) x (zext64 shamt).
Proof.
  unfold eval_sail_sop. rewrite (sail_low6 6), extract_self.
  destruct op; cbn [vm_sop eval_alu64]; unfold zext64;
    rewrite extract_zero_extend by lia.
  - apply (sail_shift_left 64 6).
  - apply (sail_shift_right 64 6).
  - apply (sail_shift_right_arith 64 6).
Qed.

Lemma eval_sopw_agreement op shamt x :
  eval_sail_sopw op shamt x = eval_alu32 (vm_sopw op) x (zext64 shamt).
Proof.
  unfold eval_sail_sopw. rewrite (sail_low32 64).
  destruct op; unfold vm_sopw, eval_alu32, zext64; cbn beta iota zeta;
    rewrite extract_zero_extend by lia.
  - now rewrite (sail_shift_left 32 5).
  - now rewrite (sail_shift_right 32 5).
  - now rewrite (sail_shift_right_arith 32 5).
Qed.

Theorem execute_shiftimm_agrees fallback h s shamt rs rd op :
  R_xregs h s ->
  let v := eval_alu64 (vm_sop op) (read_xreg h rs) (zext64 shamt) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_SHIFTIOP shamt (ST.Regidx rs) (ST.Regidx rd) op)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v.
  destruct (sail_rX_bits_runs fallback s rs) as [tr1 Hr].
  assert (Hv : eval_sail_sop op shamt (sail_xread s rs) =
    eval_alu64 (vm_sop op) (read_xreg h rs) (zext64 shamt)).
  { rewrite eval_sop_agreement, <- HR. reflexivity. }
  fold v in Hv.
  destruct (sail_wX_bits_runs fallback s rd v) as [tr2 Hw].
  exists ((tr1 ++ nil) ++ (tr2 ++ nil))%list.
  split; [|now apply R_xregs_write].
  assert (Hshape : Sail.execute_SHIFTIOP shamt (ST.Regidx rs) (ST.Regidx rd) op =
    ST.Defs.bind (ST.Defs.bind (Sail.rX_bits (ST.Regidx rs))
      (fun x => ST.returnM (eval_sail_sop op shamt x)))
      (fun v => ST.Defs.bind (Sail.wX_bits (ST.Regidx rd) v)
        (fun _ => ST.returnM Sail.RETIRE_SUCCESS))) by (destruct op; reflexivity).
  rewrite Hshape. eapply sail_run_bind with (v := v) (s1 := s).
  - eapply sail_run_bind; [exact Hr |]. rewrite <- Hv. constructor.
  - eapply sail_run_bind; [exact Hw | constructor].
Qed.

Theorem execute_shiftimm32_agrees fallback h s shamt rs rd op :
  R_xregs h s ->
  let v := eval_alu32 (vm_sopw op) (read_xreg h rs) (zext64 shamt) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_SHIFTIWOP shamt (ST.Regidx rs) (ST.Regidx rd) op)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v. unfold v.
  change (Sail.execute_SHIFTIWOP shamt (ST.Regidx rs) (ST.Regidx rd) op)
    with (sail_xunary rs rd (eval_sail_sopw op shamt)).
  rewrite <- eval_sopw_agreement. now apply sail_xunary_agrees.
Qed.

Definition eval_sail_addiw (imm : bv 12) (x : word64) : word64 :=
  @Sail.sign_extend' 32 64
    (@subrange_vec_dec 64 (@add_vec 64 x (@Sail.sign_extend' 12 64 imm)) 31 0).

Lemma eval_addiw_agreement imm x :
  eval_sail_addiw imm x = eval_alu32 Alu32ADD x (sext64 imm).
Proof.
  unfold eval_sail_addiw. rewrite (sail_low32 64).
  change (sext64 (bv_extract 0 32 (bv_add x (sext64 imm))) =
    eval_alu32 Alu32ADD x (sext64 imm)).
  rewrite bv_extract_0_bv_add_distr by lia. reflexivity.
Qed.

Theorem execute_addiw_agrees fallback h s imm rs rd :
  R_xregs h s ->
  let v := eval_alu32 Alu32ADD (read_xreg h rs) (sext64 imm) in
  exists tr,
    sail_run (with_registers fallback) (Sail.execute_ADDIW imm (ST.Regidx rs) (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v. unfold v.
  change (Sail.execute_ADDIW imm (ST.Regidx rs) (ST.Regidx rd))
    with (sail_xunary rs rd (eval_sail_addiw imm)).
  rewrite <- eval_addiw_agreement. now apply sail_xunary_agrees.
Qed.

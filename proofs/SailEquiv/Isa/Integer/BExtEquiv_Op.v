From Stdlib Require Import ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require riscv_extras sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge SailWordOps.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Open Scope Z_scope.

(* Execution-body slice for the integer bit-manipulation extension.

   This file covers the register forms
     Zbb: ANDN, ORN, XNOR        (Sail.execute_ZBB_RTYPE)
     Zbs: BSET                   (Sail.execute_ZBS_RTYPE)
   and factors each proof through the generic [sail_xbinary_agrees]
   bridge in XRegBridge.v.  Decoding, instruction dispatch, and the
   immediate forms are intentionally left to separate files. *)

(* ------------------------------------------------------------------ *)
(* Zbb: ANDN / ORN / XNOR                                             *)
(* ------------------------------------------------------------------ *)

(* The generated Sail body for [execute_ZBB_RTYPE] is a pure expression
   over the two source values.  This definition is that expression
   verbatim, so that the body-shape lemma below is purely definitional. *)
Definition eval_sail_brop_zbb (op : ST.brop_zbb) (x y : word64) : word64 :=
  match op with
  | ST.ANDN => @and_vec 64 x (@not_vec 64 y)
  | ST.ORN => @or_vec 64 x (@not_vec 64 y)
  | ST.XNOR => @not_vec 64 (@xor_vec 64 x y)
  | ST.MAX => if @Sail.zopz0zK_s 64 x y then x else y
  | ST.MAXU => if @Sail.zopz0zK_u 64 x y then x else y
  | ST.MIN => if @Sail.zopz0zI_s 64 x y then x else y
  | ST.MINU => if @Sail.zopz0zI_u 64 x y then x else y
  | ST.ROL => @Sail.rotate_bits_left 64 6 x
      (@subrange_vec_dec 64 y (Z.sub Sail.log2_xlen 1) 0)
  | ST.ROR => @Sail.rotate_bits_right 64 6 x
      (@subrange_vec_dec 64 y (Z.sub Sail.log2_xlen 1) 0)
  end.

(* The VM has the three Zbb boolean operations covered by this slice. *)
Definition vm_brop_zbb (op : ST.brop_zbb) : option BitmanipBinOp :=
  match op with
  | ST.ANDN => Some BmANDN
  | ST.ORN => Some BmORN
  | ST.XNOR => Some BmXNOR
  | _ => None
  end.

Lemma and_vec64 (x y : word64) : @and_vec 64 x y = bv_and x y.
Proof. reflexivity. Qed.

Lemma or_vec64 (x y : word64) : @or_vec 64 x y = bv_or x y.
Proof. reflexivity. Qed.

Lemma xor_vec64 (x y : word64) : @xor_vec 64 x y = bv_xor x y.
Proof. reflexivity. Qed.

Lemma not_vec64 (x : word64) : @not_vec 64 x = bv_not x.
Proof. reflexivity. Qed.

Lemma eval_brop_zbb_agreement (b : ST.brop_zbb) (op : BitmanipBinOp)
    (x y : word64) :
  vm_brop_zbb b = Some op ->
  eval_sail_brop_zbb b x y = eval_bitmanip_bin op x y.
Proof.
  intros H. destruct b; cbn [vm_brop_zbb] in H; try discriminate H.
  all: inversion H; subst op.
  all: cbn [eval_sail_brop_zbb eval_bitmanip_bin].
  all: rewrite ?and_vec64, ?or_vec64, ?xor_vec64, ?not_vec64.
  all: reflexivity.
Qed.

Lemma sail_zbb_rtype_shape (b : ST.brop_zbb) rs1 rs2 rd :
  Sail.execute_ZBB_RTYPE (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) b =
    sail_xbinary rs1 rs2 rd (eval_sail_brop_zbb b).
Proof.
  unfold Sail.execute_ZBB_RTYPE, eval_sail_brop_zbb, sail_xbinary,
    Sail.xlen, Sail.log2_xlen.
  reflexivity.
Qed.

Theorem execute_zbb_rtype_agrees fallback h s rs1 rs2 rd b op :
  R_xregs h s ->
  vm_brop_zbb b = Some op ->
  let v := eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_ZBB_RTYPE (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) b)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR Hb v. rewrite sail_zbb_rtype_shape. unfold v.
  rewrite <- (eval_brop_zbb_agreement b op
    (read_xreg h rs1) (read_xreg h rs2) Hb).
  apply sail_xbinary_agrees. exact HR.
Qed.

(* ------------------------------------------------------------------ *)
(* Zbs: BSET (register form)                                          *)
(* ------------------------------------------------------------------ *)

(* The mask built by the generated Sail body for [execute_ZBS_RTYPE]. *)
Definition sail_zbs_mask (y : word64) : word64 :=
  @riscv_extras.shift_bits_left 64 6 (@Sail.zero_extend' 1 64 ('b"1"))
    (@subrange_vec_dec 64 y 5 0).

Definition eval_sail_brop_zbs (op : ST.brop_zbs) (x y : word64) : word64 :=
  let mask := sail_zbs_mask y in
  match op with
  | ST.BCLR => @and_vec 64 x (@not_vec 64 mask)
  | ST.BEXT =>
      Sail.zero_extend' 64
        (Sail.bool_to_bit
          (@neq_vec 64 (@and_vec 64 x mask) (Sail.zeros' 64)))
  | ST.BINV => @xor_vec 64 x mask
  | ST.BSET => @or_vec 64 x mask
  end.

Definition vm_brop_zbs (op : ST.brop_zbs) : option BitmanipBinOp :=
  match op with
  | ST.BSET => Some BmBSET
  | _ => None
  end.

Lemma sail_one_zext64 : @Sail.zero_extend' 1 64 ('b"1") = Z_to_bv 64 1.
Proof.
  apply bv_eq.
  vm_compute. reflexivity.
Qed.

Lemma sail_zbs_mask_eq (y : word64) :
  sail_zbs_mask y =
    bv_shiftl (Z_to_bv 64 1)
      (Z_to_bv 64 (bv_unsigned (bv_extract 0 6 y))).
Proof.
  unfold sail_zbs_mask.
  rewrite (sail_shift_left 64 6), (sail_low6 64).
  rewrite sail_one_zext64.
  reflexivity.
Qed.

Lemma eval_brop_zbs_agreement (b : ST.brop_zbs) (op : BitmanipBinOp)
    (x y : word64) :
  vm_brop_zbs b = Some op ->
  eval_sail_brop_zbs b x y = eval_bitmanip_bin op x y.
Proof.
  intros H. destruct b; cbn [vm_brop_zbs] in H; try discriminate H.
  inversion H; subst op.
  cbn [eval_sail_brop_zbs eval_bitmanip_bin].
  rewrite ?sail_zbs_mask_eq, ?or_vec64. reflexivity.
Qed.

Lemma sail_zbs_rtype_shape (b : ST.brop_zbs) rs1 rs2 rd :
  Sail.execute_ZBS_RTYPE (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) b =
    sail_xbinary rs1 rs2 rd (eval_sail_brop_zbs b).
Proof.
  unfold Sail.execute_ZBS_RTYPE, eval_sail_brop_zbs, sail_xbinary, Sail.xlen.
  reflexivity.
Qed.

Theorem execute_zbs_rtype_agrees fallback h s rs1 rs2 rd b op :
  R_xregs h s ->
  vm_brop_zbs b = Some op ->
  let v := eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_ZBS_RTYPE (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) b)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR Hb v. rewrite sail_zbs_rtype_shape. unfold v.
  rewrite <- (eval_brop_zbs_agreement b op
    (read_xreg h rs1) (read_xreg h rs2) Hb).
  apply sail_xbinary_agrees. exact HR.
Qed.

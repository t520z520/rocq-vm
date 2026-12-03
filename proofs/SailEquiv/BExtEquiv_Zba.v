From Stdlib Require Import ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require riscv_extras sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge SailWordOps
  BExtEquiv_Op.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Open Scope Z_scope.

(* Execution-body slice for the Zba register forms.

   The generated Sail code for [execute_ZBA_RTYPE] and
   [execute_ZBA_RTYPEUW] is a read/shift/add/write fragment whose only
   parameter is the two-bit shift amount encoded in the instruction.
   This file isolates that fragment, proves the concrete shift amounts
   [0], [1], [2], [3] against the VM's [eval_bitmanip_bin], and lifts the
   result through the generic [sail_xbinary_agrees] bridge in
   XRegBridge.v.

   Covered here:
     ADDUW, SH1ADD, SH2ADD, SH3ADD
   and, from the same RTYPEUW body, the easy word-addressing variants
     SH1ADDUW, SH2ADDUW, SH3ADDUW.

   Decoding, instruction dispatch, and the immediate [SLLIUW] form are
   intentionally left to separate files. *)

(* ------------------------------------------------------------------ *)
(* Shift-amount constants                                             *)
(* ------------------------------------------------------------------ *)

Definition zba_sh0 : mword 2 := 'b"00".
Definition zba_sh1 : mword 2 := 'b"01".
Definition zba_sh2 : mword 2 := 'b"10".
Definition zba_sh3 : mword 2 := 'b"11".

(* [shift_bits_left] at the concrete RTYPE shift amounts.  The general
   lemma is just [sail_shift_left] from SailWordOps.v specialised to a
   two-bit shift operand. *)
Lemma sail_zba_shift_const (k : mword 2) (z : Z) (x : word64) :
  bv_unsigned k = z ->
  @riscv_extras.shift_bits_left 64 2 x k = bv_shiftl x (Z_to_bv 64 z).
Proof.
  intros Hk. rewrite (sail_shift_left 64 2), Hk.
  cbn [Z.to_N]. reflexivity.
Qed.

Lemma bv_shiftl_zero (x : word64) :
  bv_shiftl x (Z_to_bv 64 0) = x.
Proof.
  apply bv_eq.
  rewrite bv_shiftl_unsigned, Z_to_bv_unsigned, bv_wrap_0,
    Z.shiftl_0_r, bv_wrap_bv_unsigned.
  reflexivity.
Qed.

Lemma sail_zba_shift0 (x : word64) :
  @riscv_extras.shift_bits_left 64 2 x zba_sh0 = x.
Proof.
  unfold zba_sh0.
  assert (H : bv_unsigned ('b"00" : mword 2) = 0).
  { vm_compute. reflexivity. }
  rewrite (sail_zba_shift_const ('b"00") 0 x H).
  apply bv_shiftl_zero.
Qed.

Lemma sail_zba_shift1 (x : word64) :
  @riscv_extras.shift_bits_left 64 2 x zba_sh1 = bv_shiftl x (Z_to_bv 64 1).
Proof.
  unfold zba_sh1.
  assert (H : bv_unsigned ('b"01" : mword 2) = 1).
  { vm_compute. reflexivity. }
  exact (sail_zba_shift_const ('b"01") 1 x H).
Qed.

Lemma sail_zba_shift2 (x : word64) :
  @riscv_extras.shift_bits_left 64 2 x zba_sh2 = bv_shiftl x (Z_to_bv 64 2).
Proof.
  unfold zba_sh2.
  assert (H : bv_unsigned ('b"10" : mword 2) = 2).
  { vm_compute. reflexivity. }
  exact (sail_zba_shift_const ('b"10") 2 x H).
Qed.

Lemma sail_zba_shift3 (x : word64) :
  @riscv_extras.shift_bits_left 64 2 x zba_sh3 = bv_shiftl x (Z_to_bv 64 3).
Proof.
  unfold zba_sh3.
  assert (H : bv_unsigned ('b"11" : mword 2) = 3).
  { vm_compute. reflexivity. }
  exact (sail_zba_shift_const ('b"11") 3 x H).
Qed.

Lemma zba_add_vec64 (x y : word64) : @add_vec 64 x y = bv_add x y.
Proof. reflexivity. Qed.

(* The word forms zero-extend the low 32 bits before shifting. *)
Lemma zba_sail_zero_extend_low32 (x : word64) :
  @Sail.zero_extend' 32 64 (@subrange_vec_dec 64 x 31 0) =
    zext64 (bv_extract 0 32 x).
Proof.
  rewrite (sail_low32 64).
  unfold zext64. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Sail body slices                                                   *)
(* ------------------------------------------------------------------ *)

Definition eval_sail_zba_rtype (shamt : mword 2) (x y : word64) : word64 :=
  @add_vec 64 (@riscv_extras.shift_bits_left 64 2 x shamt) y.

Definition eval_sail_zba_rtypeuw (shamt : mword 2) (x y : word64) : word64 :=
  @add_vec 64
    (@riscv_extras.shift_bits_left 64 2
      (@Sail.zero_extend' 32 64 (@subrange_vec_dec 64 x 31 0)) shamt) y.

Lemma sail_zba_rtype_shape (shamt : mword 2) rs1 rs2 rd :
  Sail.execute_ZBA_RTYPE (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) shamt =
    sail_xbinary rs1 rs2 rd (eval_sail_zba_rtype shamt).
Proof.
  unfold Sail.execute_ZBA_RTYPE, eval_sail_zba_rtype, sail_xbinary.
  reflexivity.
Qed.

Lemma sail_zba_rtypeuw_shape (shamt : mword 2) rs1 rs2 rd :
  Sail.execute_ZBA_RTYPEUW (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) shamt =
    sail_xbinary rs1 rs2 rd (eval_sail_zba_rtypeuw shamt).
Proof.
  unfold Sail.execute_ZBA_RTYPEUW, eval_sail_zba_rtypeuw, sail_xbinary.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Bit-level agreement: ZBA_RTYPE (SH1ADD / SH2ADD / SH3ADD)          *)
(* ------------------------------------------------------------------ *)

Lemma eval_zba_rtype_sh1 (x y : word64) :
  eval_sail_zba_rtype zba_sh1 x y = eval_bitmanip_bin BmSH1ADD x y.
Proof.
  unfold eval_sail_zba_rtype.
  rewrite sail_zba_shift1.
  cbn [eval_bitmanip_bin].
  rewrite zba_add_vec64. reflexivity.
Qed.

Lemma eval_zba_rtype_sh2 (x y : word64) :
  eval_sail_zba_rtype zba_sh2 x y = eval_bitmanip_bin BmSH2ADD x y.
Proof.
  unfold eval_sail_zba_rtype.
  rewrite sail_zba_shift2.
  cbn [eval_bitmanip_bin].
  rewrite zba_add_vec64. reflexivity.
Qed.

Lemma eval_zba_rtype_sh3 (x y : word64) :
  eval_sail_zba_rtype zba_sh3 x y = eval_bitmanip_bin BmSH3ADD x y.
Proof.
  unfold eval_sail_zba_rtype.
  rewrite sail_zba_shift3.
  cbn [eval_bitmanip_bin].
  rewrite zba_add_vec64. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Bit-level agreement: ZBA_RTYPEUW                                   *)
(* ------------------------------------------------------------------ *)

Lemma eval_zba_rtypeuw_adduw (x y : word64) :
  eval_sail_zba_rtypeuw zba_sh0 x y = eval_bitmanip_bin BmADDUW x y.
Proof.
  unfold eval_sail_zba_rtypeuw.
  rewrite zba_sail_zero_extend_low32, sail_zba_shift0.
  cbn [eval_bitmanip_bin].
  rewrite zba_add_vec64. reflexivity.
Qed.

Lemma eval_zba_rtypeuw_sh1adduw (x y : word64) :
  eval_sail_zba_rtypeuw zba_sh1 x y = eval_bitmanip_bin BmSH1ADDUW x y.
Proof.
  unfold eval_sail_zba_rtypeuw.
  rewrite zba_sail_zero_extend_low32, sail_zba_shift1.
  cbn [eval_bitmanip_bin].
  rewrite zba_add_vec64. reflexivity.
Qed.

Lemma eval_zba_rtypeuw_sh2adduw (x y : word64) :
  eval_sail_zba_rtypeuw zba_sh2 x y = eval_bitmanip_bin BmSH2ADDUW x y.
Proof.
  unfold eval_sail_zba_rtypeuw.
  rewrite zba_sail_zero_extend_low32, sail_zba_shift2.
  cbn [eval_bitmanip_bin].
  rewrite zba_add_vec64. reflexivity.
Qed.

Lemma eval_zba_rtypeuw_sh3adduw (x y : word64) :
  eval_sail_zba_rtypeuw zba_sh3 x y = eval_bitmanip_bin BmSH3ADDUW x y.
Proof.
  unfold eval_sail_zba_rtypeuw.
  rewrite zba_sail_zero_extend_low32, sail_zba_shift3.
  cbn [eval_bitmanip_bin].
  rewrite zba_add_vec64. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Execution-body equivalence                                         *)
(* ------------------------------------------------------------------ *)

(* The VM uses one AST constructor for each concrete shift amount.  The
   following relation records exactly the cases covered by this file. *)
Definition vm_brop_zba_rtype (shamt : mword 2) (op : BitmanipBinOp) : Prop :=
  (shamt = zba_sh1 /\ op = BmSH1ADD) \/
  (shamt = zba_sh2 /\ op = BmSH2ADD) \/
  (shamt = zba_sh3 /\ op = BmSH3ADD).

Definition vm_brop_zba_rtypeuw (shamt : mword 2) (op : BitmanipBinOp) : Prop :=
  (shamt = zba_sh0 /\ op = BmADDUW) \/
  (shamt = zba_sh1 /\ op = BmSH1ADDUW) \/
  (shamt = zba_sh2 /\ op = BmSH2ADDUW) \/
  (shamt = zba_sh3 /\ op = BmSH3ADDUW).

Theorem execute_zba_rtype_agrees fallback h s rs1 rs2 rd shamt op :
  R_xregs h s ->
  vm_brop_zba_rtype shamt op ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_ZBA_RTYPE (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) shamt)
      s Sail.RETIRE_SUCCESS
      (sail_xwrite s rd
        (eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2))) tr /\
    R_xregs
      (write_xreg h rd
        (eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2)))
      (sail_xwrite s rd
        (eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2))).
Proof.
  intros HR Hvm.
  destruct Hvm as [[Hs Ho] | [[Hs Ho] | [Hs Ho]]]; subst.
  - rewrite sail_zba_rtype_shape.
    rewrite <- (eval_zba_rtype_sh1 (read_xreg h rs1) (read_xreg h rs2)).
    apply sail_xbinary_agrees. exact HR.
  - rewrite sail_zba_rtype_shape.
    rewrite <- (eval_zba_rtype_sh2 (read_xreg h rs1) (read_xreg h rs2)).
    apply sail_xbinary_agrees. exact HR.
  - rewrite sail_zba_rtype_shape.
    rewrite <- (eval_zba_rtype_sh3 (read_xreg h rs1) (read_xreg h rs2)).
    apply sail_xbinary_agrees. exact HR.
Qed.

Theorem execute_zba_rtypeuw_agrees fallback h s rs1 rs2 rd shamt op :
  R_xregs h s ->
  vm_brop_zba_rtypeuw shamt op ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_ZBA_RTYPEUW (ST.Regidx rs2) (ST.Regidx rs1) (ST.Regidx rd) shamt)
      s Sail.RETIRE_SUCCESS
      (sail_xwrite s rd
        (eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2))) tr /\
    R_xregs
      (write_xreg h rd
        (eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2)))
      (sail_xwrite s rd
        (eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2))).
Proof.
  intros HR Hvm.
  destruct Hvm as [[Hs Ho] | [[Hs Ho] | [[Hs Ho] | [Hs Ho]]]]; subst.
  - rewrite sail_zba_rtypeuw_shape.
    rewrite <- (eval_zba_rtypeuw_adduw (read_xreg h rs1) (read_xreg h rs2)).
    apply sail_xbinary_agrees. exact HR.
  - rewrite sail_zba_rtypeuw_shape.
    rewrite <- (eval_zba_rtypeuw_sh1adduw (read_xreg h rs1) (read_xreg h rs2)).
    apply sail_xbinary_agrees. exact HR.
  - rewrite sail_zba_rtypeuw_shape.
    rewrite <- (eval_zba_rtypeuw_sh2adduw (read_xreg h rs1) (read_xreg h rs2)).
    apply sail_xbinary_agrees. exact HR.
  - rewrite sail_zba_rtypeuw_shape.
    rewrite <- (eval_zba_rtypeuw_sh3adduw (read_xreg h rs1) (read_xreg h rs2)).
    apply sail_xbinary_agrees. exact HR.
Qed.

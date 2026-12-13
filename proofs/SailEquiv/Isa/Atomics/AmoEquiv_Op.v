From Stdlib Require Import ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord.
From Riscv Require sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailWordOps XRegBridge.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* The pure A-extension AMO operator                                  *)
(* ------------------------------------------------------------------ *)

(* The generated Sail side has no standalone AMO arithmetic function: the
   operator is the inline [stored] expression in [Sail.execute_AMO] (the
   branches at extensions/A/zaamo_insts.sail around the [mem_write_value]
   call; in the generated Rocq it is the [stored] match in
   vendor/rocq-sail-riscv/sail_riscv.v).  This definition is that expression
   verbatim, with [loaded] the value returned by [mem_read] and [rs2_val] the
   low [8*width] bits of the source register.  It intentionally does not
   model AMOCAS, which is not part of the VM's Zaamo [AmoOp].

   Scope: the lemmas below are value-level statements about that pure
   operator and the VM's [eval_amo].  They do not prove a reduction of
   [Sail.execute_AMO], nor any memory effect, event trace, or reservation
   behavior. *)
Definition sail_amo_stored (op : ST.amoop) {n : Z}
    (loaded rs2_val : mword n) : mword n :=
  match op with
  | ST.AMOSWAP => rs2_val
  | ST.AMOADD => @add_vec n rs2_val loaded
  | ST.AMOXOR => @xor_vec n rs2_val loaded
  | ST.AMOAND => @and_vec n rs2_val loaded
  | ST.AMOOR => @or_vec n rs2_val loaded
  | ST.AMOMIN =>
      if @Sail.zopz0zI_s n rs2_val loaded then rs2_val else loaded
  | ST.AMOMAX =>
      if @Sail.zopz0zK_s n rs2_val loaded then rs2_val else loaded
  | ST.AMOMINU =>
      if @Sail.zopz0zI_u n rs2_val loaded then rs2_val else loaded
  | ST.AMOMAXU =>
      if @Sail.zopz0zK_u n rs2_val loaded then rs2_val else loaded
  | ST.AMOCAS => rs2_val
  end.

(* The VM has the nine Zaamo operations but no AMOCAS. *)
Definition vm_amoop (op : ST.amoop) : option AmoOp :=
  match op with
  | ST.AMOSWAP => Some AmoSwap
  | ST.AMOADD  => Some AmoAdd
  | ST.AMOXOR  => Some AmoXor
  | ST.AMOAND  => Some AmoAnd
  | ST.AMOOR   => Some AmoOr
  | ST.AMOMIN  => Some AmoMin
  | ST.AMOMAX  => Some AmoMax
  | ST.AMOMINU => Some AmoMinu
  | ST.AMOMAXU => Some AmoMaxu
  | ST.AMOCAS  => None
  end.

(* Every generated Zaamo operation has a VM counterpart; only AMOCAS is
   outside the VM's current [AmoOp]. *)
Lemma vm_amoop_complete op :
  op <> ST.AMOCAS -> exists vop, vm_amoop op = Some vop.
Proof.
  intros H. destruct op.
  all: try (exfalso; exact (H eq_refl)).
  all: eexists; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Bool comparisons and signed/unsigned Min/Max                      *)
(* ------------------------------------------------------------------ *)

Lemma amo_ltb_decide a b : (a <? b) = bool_decide (a < b).
Proof.
  destruct (a <? b) eqn:H.
  - apply Z.ltb_lt in H. now rewrite bool_decide_true.
  - apply Z.ltb_ge in H. rewrite bool_decide_false; lia.
Qed.

Lemma amo_min_signed n (m r : mword n) :
  (if @Sail.zopz0zI_s n r m then r else m)
  = (if bool_decide (@sint n m < @sint n r) then m else r).
Proof.
  unfold Sail.zopz0zI_s. rewrite amo_ltb_decide.
  case_bool_decide as Hrm; case_bool_decide as Hmr.
  - exfalso; lia.
  - reflexivity.
  - reflexivity.
  - assert (H : bv_signed m = bv_signed r)
      by (change (@sint n m = @sint n r); lia).
    now apply (proj2 (@bv_eq_signed (Z.to_N n) m r)).
Qed.

Lemma amo_max_signed n (m r : mword n) :
  (if @Sail.zopz0zK_s n r m then r else m)
  = (if bool_decide (@sint n m > @sint n r) then m else r).
Proof.
  unfold Sail.zopz0zK_s. rewrite Z.gtb_ltb, amo_ltb_decide.
  case_bool_decide as Hlt; case_bool_decide as Hgt.
  - exfalso; lia.
  - reflexivity.
  - reflexivity.
  - assert (H : bv_signed m = bv_signed r)
      by (change (@sint n m = @sint n r); lia).
    now apply (proj2 (@bv_eq_signed (Z.to_N n) m r)).
Qed.

Lemma amo_min_unsigned n (m r : mword n) :
  (if @Sail.zopz0zI_u n r m then r else m)
  = (if bool_decide (@uint n m < @uint n r) then m else r).
Proof.
  unfold Sail.zopz0zI_u. rewrite amo_ltb_decide.
  case_bool_decide as Hrm; case_bool_decide as Hmr.
  - exfalso; lia.
  - reflexivity.
  - reflexivity.
  - assert (H : bv_unsigned m = bv_unsigned r) by
      (rewrite <- (sail_uint_unsigned n m),
               <- (sail_uint_unsigned n r); lia).
    now apply (proj2 (@bv_eq (Z.to_N n) m r)).
Qed.

Lemma amo_max_unsigned n (m r : mword n) :
  (if @Sail.zopz0zK_u n r m then r else m)
  = (if bool_decide (@uint n m > @uint n r) then m else r).
Proof.
  unfold Sail.zopz0zK_u. rewrite Z.gtb_ltb, amo_ltb_decide.
  case_bool_decide as Hlt; case_bool_decide as Hgt.
  - exfalso; lia.
  - reflexivity.
  - reflexivity.
  - assert (H : bv_unsigned m = bv_unsigned r) by
      (rewrite <- (sail_uint_unsigned n m),
               <- (sail_uint_unsigned n r); lia).
    now apply (proj2 (@bv_eq (Z.to_N n) m r)).
Qed.

(* ------------------------------------------------------------------ *)
(* Primitive word-operation bridges                                  *)
(* ------------------------------------------------------------------ *)

Lemma amo_bv_add_comm n (x y : bv n) : bv_add x y = bv_add y x.
Proof. apply bv_eq. rewrite !bv_add_unsigned. f_equal. lia. Qed.

Lemma amo_bv_xor_comm n (x y : bv n) : bv_xor x y = bv_xor y x.
Proof. apply bv_eq. rewrite !bv_xor_unsigned. apply Z.lxor_comm. Qed.

Lemma add_vec32 (x y : word32) : @add_vec 32 x y = bv_add x y.
Proof. reflexivity. Qed.
Lemma xor_vec32 (x y : word32) : @xor_vec 32 x y = bv_xor x y.
Proof. reflexivity. Qed.
Lemma and_vec32 (x y : word32) : @and_vec 32 x y = bv_and x y.
Proof. reflexivity. Qed.
Lemma or_vec32 (x y : word32) : @or_vec 32 x y = bv_or x y.
Proof. reflexivity. Qed.

Lemma add_vec64 (x y : word64) : @add_vec 64 x y = bv_add x y.
Proof. reflexivity. Qed.
Lemma xor_vec64 (x y : word64) : @xor_vec 64 x y = bv_xor x y.
Proof. reflexivity. Qed.
Lemma and_vec64 (x y : word64) : @and_vec 64 x y = bv_and x y.
Proof. reflexivity. Qed.
Lemma or_vec64 (x y : word64) : @or_vec 64 x y = bv_or x y.
Proof. reflexivity. Qed.

(* The AW4 result is zero-extended by the VM, while the Sail stored value
   itself is the low 32 bits. *)
Lemma sail_zero_extend32 (x : word32) :
  @Sail.zero_extend' 32 64 x = bv_zero_extend 64 x.
Proof. reflexivity. Qed.

Lemma bv_extract_zero_extend32 (x : word32) :
  bv_extract 0 32 (bv_zero_extend 64 x) = x.
Proof.
  apply bv_eq.
  rewrite bv_extract_0_unsigned.
  erewrite bv_zero_extend_unsigned by lia.
  apply bv_wrap_small, bv_unsigned_in_range.
Qed.

(* ------------------------------------------------------------------ *)
(* Stored-value agreement                                             *)
(* ------------------------------------------------------------------ *)

(* 64-bit AMO.  [eval_amo AW8] is exactly the VM's new-memory-value
   function; the Sail [stored] value has the same width and value for every
   symbolic pair of 64-bit operands. *)
Lemma sail_amo_stored_aw8 (op : ST.amoop) (vop : AmoOp)
    (mem rs2 : word64) :
  vm_amoop op = Some vop ->
  @sail_amo_stored op 64 mem rs2 = eval_amo AW8 vop mem rs2.
Proof.
  intros H. destruct op; cbn [vm_amoop] in H; try discriminate H;
    inversion H; subst vop; cbn [eval_amo sail_amo_stored].
  all: try reflexivity.
  - rewrite and_vec64, bv_and_comm. reflexivity.
  - rewrite or_vec64, bv_or_comm. reflexivity.
  - rewrite xor_vec64, amo_bv_xor_comm. reflexivity.
  - rewrite add_vec64, amo_bv_add_comm. reflexivity.
  - rewrite amo_min_signed. reflexivity.
  - rewrite amo_max_signed. reflexivity.
  - rewrite amo_min_unsigned, !sail_uint_unsigned. reflexivity.
  - rewrite amo_max_unsigned, !sail_uint_unsigned. reflexivity.
Qed.

(* 32-bit AMO.  The Sail operand is the low 32 bits of each 64-bit source
   (the generated [trunc (8*width)]), and the VM's AW4 result is the
   zero-extension of the corresponding 32-bit operation. *)
Lemma sail_amo_stored_aw4 (op : ST.amoop) (vop : AmoOp)
    (mem rs2 : word64) :
  vm_amoop op = Some vop ->
  @Sail.zero_extend' 32 64
    (@sail_amo_stored op 32
       (bv_extract 0 32 mem) (bv_extract 0 32 rs2))
  = eval_amo AW4 vop mem rs2.
Proof.
  intros H. destruct op; cbn [vm_amoop] in H; try discriminate H;
    inversion H; subst vop; cbn [eval_amo sail_amo_stored].
  all: try reflexivity.
  - rewrite sail_zero_extend32, and_vec32, bv_and_comm. reflexivity.
  - rewrite sail_zero_extend32, or_vec32, bv_or_comm. reflexivity.
  - rewrite sail_zero_extend32, xor_vec32, amo_bv_xor_comm. reflexivity.
  - rewrite sail_zero_extend32, add_vec32, amo_bv_add_comm. reflexivity.
  - rewrite sail_zero_extend32, amo_min_signed. reflexivity.
  - rewrite sail_zero_extend32, amo_max_signed. reflexivity.
  - rewrite sail_zero_extend32, amo_min_unsigned,
      !sail_uint_unsigned. reflexivity.
  - rewrite sail_zero_extend32, amo_max_unsigned,
      !sail_uint_unsigned. reflexivity.
Qed.

(* The same fact viewed at the Sail write width: the 32-bit [stored] value
   is exactly the low half of the VM's 64-bit [eval_amo AW4] result.  This is
   the form needed when comparing the bytes actually written by a W4 bus
   transaction. *)
Lemma sail_amo_stored_aw4_low (op : ST.amoop) (vop : AmoOp)
    (mem rs2 : word64) :
  vm_amoop op = Some vop ->
  @sail_amo_stored op 32
    (bv_extract 0 32 mem) (bv_extract 0 32 rs2)
  = bv_extract 0 32 (eval_amo AW4 vop mem rs2).
Proof.
  intros H.
  rewrite <- (sail_amo_stored_aw4 op vop mem rs2 H).
  rewrite sail_zero_extend32.
  symmetry. apply bv_extract_zero_extend32.
Qed.

(* ------------------------------------------------------------------ *)
(* Return-value width/sign extension                                 *)
(* ------------------------------------------------------------------ *)

(* [Step_AMO]'s [ret_v] expression: AW4 sign-extends the low half; AW8 is
   already 64 bits.  This is a value-level statement only; it says nothing
   about bus traces or reservations. *)
Definition vm_amo_return (aw : AtomicWidth) (old_v : word64) : word64 :=
  match aw with
  | AW4 => sext64 (bv_extract 0 32 old_v)
  | AW8 => old_v
  end.

(* [execute_AMO] passes [sign_extend' (8*width) stored] to
   [mem_write_value].  At widths 4 and 8 the source and target widths are
   equal, so this extension does not change the value. *)
Lemma sail_sign_extend_identity n (x : mword n) :
  @Sail.sign_extend' n n x = x.
Proof.
  unfold Sail.sign_extend', SailStdpp.Operators_mwords.sign_extend,
    SailStdpp.Operators_mwords.exts_vec, MachineWord.sign_extend.
  apply bv_sign_extend_idemp.
Qed.

Lemma sail_sext64_identity (x : word64) :
  @Sail.sign_extend' 64 64 x = x.
Proof. apply sail_sign_extend_identity. Qed.

(* The generated Sail return write is [sign_extend' 64 loaded] for both
   supported widths, where [loaded] is the old memory word truncated to
   8*width bits.  It agrees with the VM's [ret_v]. *)
Lemma sail_amo_return_agrees (aw : AtomicWidth) (old_v : word64) :
  (match aw with
   | AW4 => @Sail.sign_extend' 32 64 (bv_extract 0 32 old_v)
   | AW8 => @Sail.sign_extend' 64 64 old_v
   end) = vm_amo_return aw old_v.
Proof.
  destruct aw; cbn [vm_amo_return]; [reflexivity | apply sail_sext64_identity].
Qed.

From Stdlib Require Import List ZArith Lia FunctionalExtensionality.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode PMP Sv39 IntArith.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailWordOps Bitfield BareFetch FetchWordAgreement
  RamReadAdapter ClockBridge XRegBridge PCBridge SeqMacro SailMacro
  TryStepSuccess SailEarlyReturn ActiveOpImm StepEquiv HartStateEquiv
  MulEquiv_Op MulEquiv_Macro MulEquiv_Decode MulEquiv_Div
  MulEquiv_DivW MulEquiv_DivMacro MulEquiv_Active.
From RocqVMProofs.SailEquiv Require SailPostlude SailIrqUpdate.

Import ListNotations.
Open Scope Z_scope.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

(* ------------------------------------------------------------------ *)
(* Generic R-type M-extension encoding helpers.                        *)
(* ------------------------------------------------------------------ *)

Definition div_encode_m (opcode : bv 7) (funct3 : bv 3)
    (rs1 rs2 rd : reg_id) : word32 :=
  bv_concat 32 (Z_to_bv 7 0x01)
    (bv_concat 25 rs2 (bv_concat 20 rs1 (bv_concat 15 funct3
      (bv_concat 12 rd opcode)))).

Local Ltac low_concat n m := rewrite (extract_concat_low n m) by lia.
Local Ltac high_concat n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma div_encode_m_opcode opcode funct3 rs1 rs2 rd :
  bv_extract 0 7 (div_encode_m opcode funct3 rs1 rs2 rd) = opcode.
Proof.
  unfold div_encode_m. low_concat 7%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply extract_all.
Qed.

Lemma div_encode_m_rd opcode funct3 rs1 rs2 rd :
  bv_extract 7 5 (div_encode_m opcode funct3 rs1 rs2 rd) = rd.
Proof.
  unfold div_encode_m. low_concat 7%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. low_concat 3%N 12%N. high_concat 5%N 7%N.
Qed.

Lemma div_encode_m_funct3 opcode funct3 rs1 rs2 rd :
  bv_extract 12 3 (div_encode_m opcode funct3 rs1 rs2 rd) = funct3.
Proof.
  unfold div_encode_m. low_concat 7%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. high_concat 3%N 12%N.
Qed.

Lemma div_encode_m_rs1 opcode funct3 rs1 rs2 rd :
  bv_extract 15 5 (div_encode_m opcode funct3 rs1 rs2 rd) = rs1.
Proof.
  unfold div_encode_m. low_concat 7%N 25%N. low_concat 5%N 20%N.
  high_concat 5%N 15%N.
Qed.

Lemma div_encode_m_rs2 opcode funct3 rs1 rs2 rd :
  bv_extract 20 5 (div_encode_m opcode funct3 rs1 rs2 rd) = rs2.
Proof. unfold div_encode_m. low_concat 7%N 25%N. high_concat 5%N 20%N. Qed.

Lemma div_encode_m_funct7 opcode funct3 rs1 rs2 rd :
  bv_extract 25 7 (div_encode_m opcode funct3 rs1 rs2 rd) = Z_to_bv 7 0x01.
Proof. unfold div_encode_m. high_concat 7%N 25%N. Qed.

(* ------------------------------------------------------------------ *)
(* DIV/REM encodings and their pure VM decoding.                       *)
(* ------------------------------------------------------------------ *)

Definition div_funct3 (is_unsigned : bool) : bv 3 :=
  Z_to_bv 3 (if is_unsigned then 5 else 4).

Definition rem_funct3 (is_unsigned : bool) : bv 3 :=
  Z_to_bv 3 (if is_unsigned then 7 else 6).

Definition encode_div (is_unsigned : bool) (rs1 rs2 rd : reg_id) : word32 :=
  div_encode_m (Z_to_bv 7 0x33) (div_funct3 is_unsigned) rs1 rs2 rd.

Definition encode_rem (is_unsigned : bool) (rs1 rs2 rd : reg_id) : word32 :=
  div_encode_m (Z_to_bv 7 0x33) (rem_funct3 is_unsigned) rs1 rs2 rd.

Definition encode_divw (is_unsigned : bool) (rs1 rs2 rd : reg_id) : word32 :=
  div_encode_m (Z_to_bv 7 0x3b) (div_funct3 is_unsigned) rs1 rs2 rd.

Definition encode_remw (is_unsigned : bool) (rs1 rs2 rd : reg_id) : word32 :=
  div_encode_m (Z_to_bv 7 0x3b) (rem_funct3 is_unsigned) rs1 rs2 rd.

Theorem vm_decode_div is_unsigned rs1 rs2 rd :
  decode32 (encode_div is_unsigned rs1 rs2 rd) =
    Some (I_MulDiv (if is_unsigned then MdDIVU else MdDIV) rd rs1 rs2).
Proof.
  unfold decode32, encode_div.
  rewrite div_encode_m_opcode;
    change (bv_unsigned (Z_to_bv 7 0x33)) with 0x33; cbn iota.
  rewrite div_encode_m_funct7;
    change (bv_unsigned (Z_to_bv 7 0x01)) with 0x01; cbn iota.
  rewrite div_encode_m_funct3, div_encode_m_rd, div_encode_m_rs1,
    div_encode_m_rs2.
  destruct is_unsigned; reflexivity.
Qed.

Theorem vm_decode_rem is_unsigned rs1 rs2 rd :
  decode32 (encode_rem is_unsigned rs1 rs2 rd) =
    Some (I_MulDiv (if is_unsigned then MdREMU else MdREM) rd rs1 rs2).
Proof.
  unfold decode32, encode_rem.
  rewrite div_encode_m_opcode;
    change (bv_unsigned (Z_to_bv 7 0x33)) with 0x33; cbn iota.
  rewrite div_encode_m_funct7;
    change (bv_unsigned (Z_to_bv 7 0x01)) with 0x01; cbn iota.
  rewrite div_encode_m_funct3, div_encode_m_rd, div_encode_m_rs1,
    div_encode_m_rs2.
  destruct is_unsigned; reflexivity.
Qed.

Theorem vm_decode_divw is_unsigned rs1 rs2 rd :
  decode32 (encode_divw is_unsigned rs1 rs2 rd) =
    Some (I_MulDiv32 (if is_unsigned then Md32DIVU else Md32DIV) rd rs1 rs2).
Proof.
  unfold decode32, encode_divw.
  rewrite div_encode_m_opcode;
    change (bv_unsigned (Z_to_bv 7 0x3b)) with 0x3b; cbn iota.
  rewrite div_encode_m_funct7;
    change (bv_unsigned (Z_to_bv 7 0x01)) with 0x01; cbn iota.
  rewrite div_encode_m_funct3, div_encode_m_rd, div_encode_m_rs1,
    div_encode_m_rs2.
  destruct is_unsigned; reflexivity.
Qed.

Theorem vm_decode_remw is_unsigned rs1 rs2 rd :
  decode32 (encode_remw is_unsigned rs1 rs2 rd) =
    Some (I_MulDiv32 (if is_unsigned then Md32REMU else Md32REM) rd rs1 rs2).
Proof.
  unfold decode32, encode_remw.
  rewrite div_encode_m_opcode;
    change (bv_unsigned (Z_to_bv 7 0x3b)) with 0x3b; cbn iota.
  rewrite div_encode_m_funct7;
    change (bv_unsigned (Z_to_bv 7 0x01)) with 0x01; cbn iota.
  rewrite div_encode_m_funct3, div_encode_m_rd, div_encode_m_rs1,
    div_encode_m_rs2.
  destruct is_unsigned; reflexivity.
Qed.

(* The low two bits identify a non-compressed instruction. *)
Lemma encode_div_low_two is_unsigned rs1 rs2 rd :
  bv_extract 0 2 (encode_div is_unsigned rs1 rs2 rd) = Z_to_bv 2 3.
Proof.
  unfold encode_div, div_encode_m.
  low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N.
  low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply bv_eq. reflexivity.
Qed.

Lemma encode_rem_low_two is_unsigned rs1 rs2 rd :
  bv_extract 0 2 (encode_rem is_unsigned rs1 rs2 rd) = Z_to_bv 2 3.
Proof.
  unfold encode_rem, div_encode_m.
  low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N.
  low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply bv_eq. reflexivity.
Qed.

Lemma encode_divw_low_two is_unsigned rs1 rs2 rd :
  bv_extract 0 2 (encode_divw is_unsigned rs1 rs2 rd) = Z_to_bv 2 3.
Proof.
  unfold encode_divw, div_encode_m.
  low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N.
  low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply bv_eq. reflexivity.
Qed.

Lemma encode_remw_low_two is_unsigned rs1 rs2 rd :
  bv_extract 0 2 (encode_remw is_unsigned rs1 rs2 rd) = Z_to_bv 2 3.
Proof.
  unfold encode_remw, div_encode_m.
  low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N.
  low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply bv_eq. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Prefix extraction for the six M-extension decoder arms.             *)
(* ------------------------------------------------------------------ *)

Local Lemma let_head_eq {A B} (x : A) (f : A -> B) (rhs : B) :
  f x = rhs ->
  (let v := x in f v) = rhs.
Proof. intros H. exact H. Qed.

Local Lemma eq_vec_7_false_of_ne (x y : mword 7) :
  (x = Z_to_bv 7 0x33 \/ x = Z_to_bv 7 0x3b) ->
  @eq_vec 7 (Z_to_bv 7 0x33) y = false ->
  @eq_vec 7 (Z_to_bv 7 0x3b) y = false ->
  @eq_vec 7 x y = false.
Proof.
  intros [-> | ->] H33 H3b.
  - exact H33.
  - exact H3b.
Qed.

Local Lemma eq_vec_32_false_by_low7 (w y : mword 32) :
  (bv_extract 0 7 w = Z_to_bv 7 0x33 \/ bv_extract 0 7 w = Z_to_bv 7 0x3b) ->
  @eq_vec 7 (Z_to_bv 7 0x33) (bv_extract 0 7 y) = false ->
  @eq_vec 7 (Z_to_bv 7 0x3b) (bv_extract 0 7 y) = false ->
  @eq_vec 32 w y = false.
Proof.
  intros Hw H33 H3b. apply eq_vec_false_iff. intro Heq.
  apply (f_equal (bv_extract 0 7)) in Heq.
  destruct Hw as [Hw | Hw]; rewrite Hw in Heq.
  - assert (Ht : @eq_vec 7 (Z_to_bv 7 0x33) (Z_to_bv 7 0x33) = true).
    { apply eq_vec_true_iff. reflexivity. }
    rewrite <- Heq in H33. rewrite Ht in H33. discriminate.
  - assert (Ht : @eq_vec 7 (Z_to_bv 7 0x3b) (Z_to_bv 7 0x3b) = true).
    { apply eq_vec_true_iff. reflexivity. }
    rewrite <- Heq in H3b. rewrite Ht in H3b. discriminate.
Qed.

Local Lemma eq_vec_15_false_by_low7 (w : mword 15) (y : mword 15) :
  (bv_extract 0 7 w = Z_to_bv 7 0x33 \/ bv_extract 0 7 w = Z_to_bv 7 0x3b) ->
  @eq_vec 7 (Z_to_bv 7 0x33) (bv_extract 0 7 y) = false ->
  @eq_vec 7 (Z_to_bv 7 0x3b) (bv_extract 0 7 y) = false ->
  @eq_vec 15 w y = false.
Proof.
  intros Hw H33 H3b. apply eq_vec_false_iff. intro Heq.
  apply (f_equal (bv_extract 0 7)) in Heq.
  destruct Hw as [Hw | Hw]; rewrite Hw in Heq.
  - assert (Ht : @eq_vec 7 (Z_to_bv 7 0x33) (Z_to_bv 7 0x33) = true).
    { apply eq_vec_true_iff. reflexivity. }
    rewrite <- Heq in H33. rewrite Ht in H33. discriminate.
  - assert (Ht : @eq_vec 7 (Z_to_bv 7 0x3b) (Z_to_bv 7 0x3b) = true).
    { apply eq_vec_true_iff. reflexivity. }
    rewrite <- Heq in H3b. rewrite Ht in H3b. discriminate.
Qed.

Local Lemma low7_subrange_15 (w : mword 32) :
  bv_extract 0 7 (subrange_vec_dec w 14 0) = bv_extract 0 7 w.
Proof.
  rewrite (sail_low15 32). apply bv_eq.
  rewrite !bv_extract_0_unsigned, !bv_wrap_bv_wrap by lia.
  reflexivity.
Qed.

Definition div_ext_arms (w : mword 32) (tail : ST.M ST.instruction) :
    ST.M ST.instruction :=
  let v__1532 := w in
  ST.Defs.bind (if andb
        (let mapping105_ : mword 5 := subrange_vec_dec v__1532 11 7 in
         let mapping104_ : mword 3 := subrange_vec_dec v__1532 14 12 in
         let mapping103_ : mword 5 := subrange_vec_dec v__1532 19 15 in
         let mapping102_ : mword 5 := subrange_vec_dec v__1532 24 20 in
         andb (Sail.encdec_reg_backwards_matches mapping102_)
           (andb (Sail.encdec_reg_backwards_matches mapping103_)
              (andb (Sail.encdec_mul_op_backwards_matches mapping104_)
                 (Sail.encdec_reg_backwards_matches mapping105_))))
        (andb (eq_vec (subrange_vec_dec v__1532 31 25) (('b"0000001") : mword 7))
           (eq_vec (subrange_vec_dec v__1532 6 0) (('b"0110011") : mword 7)))
   then
     let mapping105_ : mword 5 := subrange_vec_dec v__1532 11 7 in
     let mapping104_ : mword 3 := subrange_vec_dec v__1532 14 12 in
     let mapping103_ : mword 5 := subrange_vec_dec v__1532 19 15 in
     let mapping102_ : mword 5 := subrange_vec_dec v__1532 24 20 in
     ST.Defs.bind (Sail.encdec_reg_backwards mapping102_) (fun w__188 =>
     ST.Defs.bind (Sail.encdec_reg_backwards mapping103_) (fun w__189 =>
     ST.Defs.bind (Sail.encdec_mul_op_backwards mapping104_) (fun w__190 =>
     ST.Defs.bind (Sail.encdec_reg_backwards mapping105_) (fun w__191 =>
     match (w__188, w__189, w__190, w__191) with
     | (rs2, rs1, mul_op, rd) =>
         ST.Defs.bind (ST.Defs.or_boolM (Sail.currentlyEnabled ST.Ext_M)
             (Sail.currentlyEnabled ST.Ext_Zmmul))
           (fun w__194 =>
            ST.returnM (if w__194 then Some (ST.MUL (rs2, rs1, rd, mul_op)) else None))
     end))))
   else ST.returnM None) (fun w__197 =>
  match w__197 with
  | Some result' => ST.returnM result'
  | None =>
  let v__1528 := w in
  ST.Defs.bind (if andb
        (let mapping109_ : mword 5 := subrange_vec_dec v__1528 11 7 in
         let mapping108_ : mword 1 := subrange_vec_dec v__1528 12 12 in
         let mapping107_ : mword 5 := subrange_vec_dec v__1528 19 15 in
         let mapping106_ : mword 5 := subrange_vec_dec v__1528 24 20 in
         andb (Sail.encdec_reg_backwards_matches mapping106_)
           (andb (Sail.encdec_reg_backwards_matches mapping107_)
              (andb (Sail.bool_bit_backwards_matches mapping108_)
                 (Sail.encdec_reg_backwards_matches mapping109_))))
        (andb (eq_vec (subrange_vec_dec v__1528 31 25) (('b"0000001") : mword 7))
           (andb (eq_vec (subrange_vec_dec v__1528 14 13) (('b"10") : mword 2))
              (eq_vec (subrange_vec_dec v__1528 6 0) (('b"0110011") : mword 7))))
   then
     let mapping109_ : mword 5 := subrange_vec_dec v__1528 11 7 in
     let mapping108_ : mword 1 := subrange_vec_dec v__1528 12 12 in
     let mapping107_ : mword 5 := subrange_vec_dec v__1528 19 15 in
     let mapping106_ : mword 5 := subrange_vec_dec v__1528 24 20 in
     ST.Defs.bind (Sail.encdec_reg_backwards mapping106_) (fun w__198 =>
     ST.Defs.bind (Sail.encdec_reg_backwards mapping107_) (fun w__199 =>
     ST.Defs.bind (Sail.encdec_reg_backwards mapping109_) (fun w__200 =>
     match (w__198, w__199, Sail.bool_bit_backwards mapping108_, w__200) with
     | (rs2, rs1, is_unsigned, rd) =>
         ST.Defs.bind (Sail.currentlyEnabled ST.Ext_M) (fun w__201 =>
         ST.returnM (if w__201 then Some (ST.DIV (rs2, rs1, rd, is_unsigned)) else None))
     end)))
   else ST.returnM None) (fun w__204 =>
  match w__204 with
  | Some result' => ST.returnM result'
  | None =>
  let v__1524 := w in
  ST.Defs.bind (if andb
        (let mapping113_ : mword 5 := subrange_vec_dec v__1524 11 7 in
         let mapping112_ : mword 1 := subrange_vec_dec v__1524 12 12 in
         let mapping111_ : mword 5 := subrange_vec_dec v__1524 19 15 in
         let mapping110_ : mword 5 := subrange_vec_dec v__1524 24 20 in
         andb (Sail.encdec_reg_backwards_matches mapping110_)
           (andb (Sail.encdec_reg_backwards_matches mapping111_)
              (andb (Sail.bool_bit_backwards_matches mapping112_)
                 (Sail.encdec_reg_backwards_matches mapping113_))))
        (andb (eq_vec (subrange_vec_dec v__1524 31 25) (('b"0000001") : mword 7))
           (andb (eq_vec (subrange_vec_dec v__1524 14 13) (('b"11") : mword 2))
              (eq_vec (subrange_vec_dec v__1524 6 0) (('b"0110011") : mword 7))))
   then
     let mapping113_ : mword 5 := subrange_vec_dec v__1524 11 7 in
     let mapping112_ : mword 1 := subrange_vec_dec v__1524 12 12 in
     let mapping111_ : mword 5 := subrange_vec_dec v__1524 19 15 in
     let mapping110_ : mword 5 := subrange_vec_dec v__1524 24 20 in
     ST.Defs.bind (Sail.encdec_reg_backwards mapping110_) (fun w__205 =>
     ST.Defs.bind (Sail.encdec_reg_backwards mapping111_) (fun w__206 =>
     ST.Defs.bind (Sail.encdec_reg_backwards mapping113_) (fun w__207 =>
     match (w__205, w__206, Sail.bool_bit_backwards mapping112_, w__207) with
     | (rs2, rs1, is_unsigned, rd) =>
         ST.Defs.bind (Sail.currentlyEnabled ST.Ext_M) (fun w__208 =>
         ST.returnM (if w__208 then Some (ST.REM (rs2, rs1, rd, is_unsigned)) else None))
     end)))
   else ST.returnM None) (fun w__211 =>
  match w__211 with
  | Some result' => ST.returnM result'
  | None =>
  let v__1520 := w in
  ST.Defs.bind (if andb
        (let mapping116_ : mword 5 := subrange_vec_dec v__1520 11 7 in
         let mapping115_ : mword 5 := subrange_vec_dec v__1520 19 15 in
         let mapping114_ : mword 5 := subrange_vec_dec v__1520 24 20 in
         andb (Sail.encdec_reg_backwards_matches mapping114_)
           (andb (Sail.encdec_reg_backwards_matches mapping115_)
              (Sail.encdec_reg_backwards_matches mapping116_)))
        (andb (eq_vec (subrange_vec_dec v__1520 31 25) (('b"0000001") : mword 7))
           (andb (eq_vec (subrange_vec_dec v__1520 14 12) (('b"000") : mword 3))
              (eq_vec (subrange_vec_dec v__1520 6 0) (('b"0111011") : mword 7))))
   then
     let mapping116_ : mword 5 := subrange_vec_dec v__1520 11 7 in
     let mapping115_ : mword 5 := subrange_vec_dec v__1520 19 15 in
     let mapping114_ : mword 5 := subrange_vec_dec v__1520 24 20 in
     ST.Defs.bind (Sail.encdec_reg_backwards mapping114_) (fun w__212 =>
     ST.Defs.bind (Sail.encdec_reg_backwards mapping115_) (fun w__213 =>
     ST.Defs.bind (Sail.encdec_reg_backwards mapping116_) (fun w__214 =>
     match (w__212, w__213, w__214) with
     | (rs2, rs1, rd) =>
         ST.Defs.bind
           (ST.Defs.and_boolM (ST.returnM (Z.eqb Sail.xlen 64))
              (ST.Defs.or_boolM (Sail.currentlyEnabled ST.Ext_M)
                 (Sail.currentlyEnabled ST.Ext_Zmmul)))
           (fun w__218 =>
            ST.returnM (if w__218 then Some (ST.MULW (rs2, rs1, rd)) else None))
     end)))
   else ST.returnM None) (fun w__221 =>
  match w__221 with
  | Some result' => ST.returnM result'
  | None =>
  let v__1516 := w in
  ST.Defs.bind (if andb
        (let mapping120_ : mword 5 := subrange_vec_dec v__1516 11 7 in
         let mapping119_ : mword 1 := subrange_vec_dec v__1516 12 12 in
         let mapping118_ : mword 5 := subrange_vec_dec v__1516 19 15 in
         let mapping117_ : mword 5 := subrange_vec_dec v__1516 24 20 in
         andb (Sail.encdec_reg_backwards_matches mapping117_)
           (andb (Sail.encdec_reg_backwards_matches mapping118_)
              (andb (Sail.bool_bit_backwards_matches mapping119_)
                 (Sail.encdec_reg_backwards_matches mapping120_))))
        (andb (eq_vec (subrange_vec_dec v__1516 31 25) (('b"0000001") : mword 7))
           (andb (eq_vec (subrange_vec_dec v__1516 14 13) (('b"10") : mword 2))
              (eq_vec (subrange_vec_dec v__1516 6 0) (('b"0111011") : mword 7))))
   then
     let mapping120_ : mword 5 := subrange_vec_dec v__1516 11 7 in
     let mapping119_ : mword 1 := subrange_vec_dec v__1516 12 12 in
     let mapping118_ : mword 5 := subrange_vec_dec v__1516 19 15 in
     let mapping117_ : mword 5 := subrange_vec_dec v__1516 24 20 in
     ST.Defs.bind (Sail.encdec_reg_backwards mapping117_) (fun w__222 =>
     ST.Defs.bind (Sail.encdec_reg_backwards mapping118_) (fun w__223 =>
     ST.Defs.bind (Sail.encdec_reg_backwards mapping120_) (fun w__224 =>
     match (w__222, w__223, Sail.bool_bit_backwards mapping119_, w__224) with
     | (rs2, rs1, is_unsigned, rd) =>
         ST.Defs.bind
           (ST.Defs.and_boolM (ST.returnM (Z.eqb Sail.xlen 64))
              (Sail.currentlyEnabled ST.Ext_M))
           (fun w__226 =>
            ST.returnM (if w__226 then Some (ST.DIVW (rs2, rs1, rd, is_unsigned)) else None))
     end)))
   else ST.returnM None) (fun w__229 =>
  match w__229 with
  | Some result' => ST.returnM result'
  | None =>
  let v__1512 := w in
  ST.Defs.bind (if andb
        (let mapping124_ : mword 5 := subrange_vec_dec v__1512 11 7 in
         let mapping123_ : mword 1 := subrange_vec_dec v__1512 12 12 in
         let mapping122_ : mword 5 := subrange_vec_dec v__1512 19 15 in
         let mapping121_ : mword 5 := subrange_vec_dec v__1512 24 20 in
         andb (Sail.encdec_reg_backwards_matches mapping121_)
           (andb (Sail.encdec_reg_backwards_matches mapping122_)
              (andb (Sail.bool_bit_backwards_matches mapping123_)
                 (Sail.encdec_reg_backwards_matches mapping124_))))
        (andb (eq_vec (subrange_vec_dec v__1512 31 25) (('b"0000001") : mword 7))
           (andb (eq_vec (subrange_vec_dec v__1512 14 13) (('b"11") : mword 2))
              (eq_vec (subrange_vec_dec v__1512 6 0) (('b"0111011") : mword 7))))
   then
     let mapping124_ : mword 5 := subrange_vec_dec v__1512 11 7 in
     let mapping123_ : mword 1 := subrange_vec_dec v__1512 12 12 in
     let mapping122_ : mword 5 := subrange_vec_dec v__1512 19 15 in
     let mapping121_ : mword 5 := subrange_vec_dec v__1512 24 20 in
     ST.Defs.bind (Sail.encdec_reg_backwards mapping121_) (fun w__230 =>
     ST.Defs.bind (Sail.encdec_reg_backwards mapping122_) (fun w__231 =>
     ST.Defs.bind (Sail.encdec_reg_backwards mapping124_) (fun w__232 =>
     match (w__230, w__231, Sail.bool_bit_backwards mapping123_, w__232) with
     | (rs2, rs1, is_unsigned, rd) =>
         ST.Defs.bind
           (ST.Defs.and_boolM (ST.returnM (Z.eqb Sail.xlen 64))
              (Sail.currentlyEnabled ST.Ext_M))
           (fun w__234 =>
            ST.returnM (if w__234 then Some (ST.REMW (rs2, rs1, rd, is_unsigned)) else None))
     end)))
   else ST.returnM None) (fun w__237 =>
  match w__237 with
  | Some result' => ST.returnM result'
  | None => tail
  end) end) end) end) end) end).

(* ------------------------------------------------------------------ *)
(* Basic Sail decoding helpers.                                       *)
(* ------------------------------------------------------------------ *)

Local Lemma reg_decoding_matches (r : reg_id) :
  Sail.encdec_reg_backwards_matches r = true.
Proof. reflexivity. Qed.

Local Lemma reg_decoding_id (r : reg_id) :
  Sail.encdec_reg_backwards r = ST.returnM (ST.Regidx r).
Proof.
  unfold Sail.encdec_reg_backwards. cbn [Sail.base_E_enabled Sail.regidx_bit_width].
  change (ST.returnM (ST.Regidx (TypeCasts.autocast (T := Values.mword)
    (@subrange_vec_dec 5 r 4 0))) = ST.returnM (ST.Regidx r)).
  now rewrite TypeCasts.autocast_refl, (sail_low5 5), extract_all.
Qed.

Local Lemma pause_disabled :
  Sail.currentlyEnabled ST.Ext_Zihintpause = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Local Lemma lp_disabled :
  Sail.currentlyEnabled ST.Ext_Zicfilp = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Local Lemma and_boolM_false (m : ST.M bool) :
  ST.Defs.and_boolM (ST.returnM false) m = ST.returnM false.
Proof. reflexivity. Qed.

Local Lemma skip_arm {A} (m : ST.M (option A)) (k rhs : ST.M A) :
  m = ST.returnM None ->
  k = rhs ->
  ST.Defs.bind m (fun w => match w with Some r => ST.returnM r | None => k end) = rhs.
Proof. intros -> ->. reflexivity. Qed.

Lemma div_ext_arms_prefix (w : mword 32) :
  (bv_extract 0 7 w = Z_to_bv 7 0x33 \/ bv_extract 0 7 w = Z_to_bv 7 0x3b) ->
  bv_extract 25 7 w = Z_to_bv 7 0x01 ->
  exists tail, Sail.ext_decode w = div_ext_arms w tail.
Proof.
  intros Hop Hf7.
  eexists.
  unfold Sail.ext_decode, Sail.encdec_backwards.
  eapply let_head_eq. eapply let_head_eq.
  (* Arm 1: ZICBOP *)
  eapply skip_arm.
  { cbn zeta.
    assert (H15 : eq_vec (subrange_vec_dec w 14 0) ('b"110000000010011") = false).
    { apply eq_vec_15_false_by_low7;
        [rewrite low7_subrange_15; exact Hop | vm_compute; reflexivity |
         vm_compute; reflexivity]. }
    rewrite H15, Bool.andb_false_r. reflexivity. }
  eapply let_head_eq.
  (* Arm 2: NTL *)
  eapply skip_arm.
  { cbn zeta.
    assert (H7 : eq_vec (subrange_vec_dec w 31 25) ('b"0000000") = false).
    { rewrite (sail_slice_funct7 w), Hf7. vm_compute. reflexivity. }
    rewrite H7, Bool.andb_false_l, Bool.andb_false_r. reflexivity. }
  eapply let_head_eq.
  (* Arm 3: PAUSE / LPAD / UTYPE (PAUSE already reduced by conversion) *)
  eapply skip_arm.
  { rewrite lp_disabled, and_boolM_false.
    change (ST.Defs.bind (ST.returnM false) ?k) with (k false). cbn iota.
    cbn zeta.
    assert (Huop : Sail.encdec_uop_backwards_matches (subrange_vec_dec w 6 0) = false).
    { rewrite (sail_low7 32). destruct Hop as [-> | ->]; vm_compute; reflexivity. }
    rewrite Huop, Bool.andb_false_r. reflexivity. }
  (* Arms 4..36 *)
  repeat (
    eapply let_head_eq;
    eapply skip_arm;
    [ cbn zeta;
      repeat match goal with
      | |- context [eq_vec (subrange_vec_dec w 6 0) ?lit] =>
        let H := fresh in
        assert (H : eq_vec (subrange_vec_dec w 6 0) lit = false) by
          (rewrite (sail_low7 32); apply eq_vec_7_false_of_ne;
           [exact Hop | vm_compute; reflexivity | vm_compute; reflexivity]);
        rewrite H; clear H; rewrite ?Bool.andb_false_l, ?Bool.andb_false_r
      | |- context [eq_vec (subrange_vec_dec w 31 25) ?lit] =>
        let H := fresh in
        assert (H : eq_vec (subrange_vec_dec w 31 25) lit = false) by
          (rewrite (sail_slice_funct7 w), Hf7; vm_compute; reflexivity);
        rewrite H; clear H; rewrite ?Bool.andb_false_l, ?Bool.andb_false_r
      | |- context [eq_vec w ?lit] =>
        let H := fresh in
        assert (H : eq_vec w lit = false) by
          (apply eq_vec_32_false_by_low7;
           [exact Hop | vm_compute; reflexivity | vm_compute; reflexivity]);
        rewrite H; clear H
      end;
      reflexivity
    | ]).
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Bit-slice helpers and the runtime misa.M check.                     *)
(* ------------------------------------------------------------------ *)

Local Lemma subrange_12_12_div_encode_m opcode funct3 rs1 rs2 rd :
  @subrange_vec_dec 32 (div_encode_m opcode funct3 rs1 rs2 rd) 12 12 =
    bv_extract 0 1 funct3.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  change (bv_extract 12 1 (div_encode_m opcode funct3 rs1 rs2 rd) =
    bv_extract 0 1 funct3).
  rewrite <- (div_encode_m_funct3 opcode funct3 rs1 rs2 rd) at 2.
  apply bv_eq. rewrite !bv_extract_unsigned.
  unfold bv_wrap, bv_modulus. rewrite !Z.shiftr_div_pow2 by lia.
  change (Z.of_N 12) with 12%Z. change (Z.of_N 1) with 1%Z.
  change (Z.of_N 3) with 3%Z.
  change (2 ^ 0) with 1%Z. rewrite Z.div_1_r.
  set (a := bv_unsigned (div_encode_m opcode funct3 rs1 rs2 rd) / 2 ^ 12).
  rewrite (Z.div_mod a 8) at 1 by lia.
  replace (8 * (a / 8) + a mod 8)
    with (a mod 8 + (4 * (a / 8)) * 2) by ring.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Local Lemma subrange_14_13_div_encode_m opcode funct3 rs1 rs2 rd :
  @subrange_vec_dec 32 (div_encode_m opcode funct3 rs1 rs2 rd) 14 13 =
    bv_extract 1 2 funct3.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  change (bv_extract 13 2 (div_encode_m opcode funct3 rs1 rs2 rd) =
    bv_extract 1 2 funct3).
  rewrite <- (div_encode_m_funct3 opcode funct3 rs1 rs2 rd) at 2.
  apply bv_eq. rewrite !bv_extract_unsigned.
  unfold bv_wrap, bv_modulus. rewrite !Z.shiftr_div_pow2 by lia.
  change (Z.of_N 13) with 13%Z. change (Z.of_N 12) with 12%Z.
  change (Z.of_N 1) with 1%Z. change (Z.of_N 2) with 2%Z.
  change (Z.of_N 3) with 3%Z.
  replace (2 ^ 13) with (2 ^ 12 * 2) by reflexivity.
  rewrite <- Z.div_div by lia.
  set (a := bv_unsigned (div_encode_m opcode funct3 rs1 rs2 rd) / 2 ^ 12).
  rewrite (Z.div_mod a 8) at 1 by lia.
  replace (8 * (a / 8) + a mod 8)
    with (a mod 8 + (4 * (a / 8)) * 2) by ring.
  change (2 ^ 1) with 2%Z.
  rewrite Z.div_add by lia.
  change (2 ^ 2) with 4%Z.
  replace (4 * (a / 8)) with ((a / 8) * 4) by ring.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Local Lemma div_misa_M_bit (v : mword 64) :
  Sail._get_Misa_M v = bv_extract 12 1 v.
Proof.
  unfold Sail._get_Misa_M, subrange_vec_dec.
  rewrite autocast_refl. unfold to_word_idx.
  rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Local Lemma currentlyEnabled_Ext_M_eval :
  Sail.currentlyEnabled ST.Ext_M =
  ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.misa)) (fun w =>
    ST.returnM (eq_vec (Sail._get_Misa_M w) ('b"1"))).
Proof.
  vm_compute. reflexivity.
Qed.

Lemma div_currentlyEnabled_Ext_M_run {S} (handle : effect_handler_on S)
    (st1 st2 : S) (misa_val : mword 64) :
  handle _ (SI.RegRead (ST.R_bitvector_64 ST.misa) None) st1 =
    Some (misa_val, st2) ->
  bv_extract 12 1 misa_val = Z_to_bv 1 1 ->
  sail_run handle (Sail.currentlyEnabled ST.Ext_M) st1 true st2
    [SI.IEvent (SI.RegRead (ST.R_bitvector_64 ST.misa) None) misa_val].
Proof.
  intros Hread Hmisa.
  rewrite currentlyEnabled_Ext_M_eval.
  unfold ST.Defs.read_reg, ST.Defs.bind, ST.returnM.
  econstructor; [exact Hread |].
  rewrite div_misa_M_bit, Hmisa.
  change (eq_vec (Z_to_bv 1 1 : mword 1) ('b"1")) with true.
  constructor.
Qed.

(* ------------------------------------------------------------------ *)
(* Symbolic Sail ext_decode runs for DIV / REM and the word forms.     *)
(* ------------------------------------------------------------------ *)

Local Lemma sail_run_bind_ret_some {S A} (handle : effect_handler_on S)
    (m : ST.M (option A)) (k : ST.M A) st1 st2 v tr :
  sail_run handle m st1 (Some v) st2 tr ->
  sail_run handle
    (ST.Defs.bind m (fun w => match w with Some r => ST.returnM r | None => k end))
    st1 v st2 tr.
Proof.
  intro Hm.
  rewrite <- (app_nil_r tr).
  eapply sail_run_bind; [exact Hm | constructor].
Qed.

Local Lemma sail_run_bind_ret_none {S A} (handle : effect_handler_on S)
    (k : ST.M A) st1 st2 v tr :
  sail_run handle k st1 v st2 tr ->
  sail_run handle
    (ST.Defs.bind (ST.returnM None)
      (fun w => match w with Some r => ST.returnM r | None => k end))
    st1 v st2 tr.
Proof. intro Hk. exact Hk. Qed.

Local Lemma sail_run_or_boolM_true {S} (handle : effect_handler_on S)
    (m1 m2 : ST.M bool) st1 st2 tr :
  sail_run handle m1 st1 true st2 tr ->
  sail_run handle (ST.Defs.or_boolM m1 m2) st1 true st2 tr.
Proof.
  intro Hm1.
  unfold ST.Defs.or_boolM.
  rewrite <- (app_nil_r tr).
  eapply sail_run_bind; [exact Hm1 | constructor].
Qed.

Local Lemma sail_run_and_boolM_true_left {S} (handle : effect_handler_on S)
    (m2 : ST.M bool) st1 st2 tr :
  sail_run handle m2 st1 true st2 tr ->
  sail_run handle (ST.Defs.and_boolM (ST.returnM true) m2) st1 true st2 tr.
Proof. intro Hm2. exact Hm2. Qed.

Local Ltac peel_div_prefix_and_slices :=
  lazymatch goal with
  | |- sail_run _ (Sail.ext_decode ?w) _ _ _ _ =>
    let tail := fresh "tail" in
    let Hpref := fresh "Hpref" in
    destruct (div_ext_arms_prefix w
      ltac:(rewrite div_encode_m_opcode;
            first [left; reflexivity | right; reflexivity])
      ltac:(rewrite div_encode_m_funct7; reflexivity)) as [tail Hpref];
    rewrite Hpref; clear Hpref;
    unfold div_ext_arms; cbn zeta;
    rewrite ?(sail_low7 32), ?sail_slice_funct7, ?sail_slice_funct3,
            ?sail_slice_rs2, ?sail_slice_rs1, ?sail_slice_rd,
            ?subrange_12_12_div_encode_m, ?subrange_14_13_div_encode_m,
            ?div_encode_m_opcode, ?div_encode_m_funct7,
            ?div_encode_m_funct3, ?div_encode_m_rs2, ?div_encode_m_rs1,
            ?div_encode_m_rd, ?reg_decoding_matches, ?reg_decoding_id
  end.

Local Ltac eval_ground_bool_subterm :=
  repeat match goal with
  | |- context [@eq_vec ?n ?a ?b] =>
      let r := eval vm_compute in (@eq_vec n a b) in
      change (@eq_vec n a b) with r
  | |- context [Sail.encdec_mul_op_backwards_matches ?a] =>
      let r := eval vm_compute in (Sail.encdec_mul_op_backwards_matches a) in
      change (Sail.encdec_mul_op_backwards_matches a) with r
  | |- context [Sail.bool_bit_backwards_matches ?a] =>
      let r := eval vm_compute in (Sail.bool_bit_backwards_matches a) in
      change (Sail.bool_bit_backwards_matches a) with r
  | |- context [Sail.bool_bit_backwards ?a] =>
      let r := eval vm_compute in (Sail.bool_bit_backwards a) in
      change (Sail.bool_bit_backwards a) with r
  | |- context [Z.eqb Sail.xlen 64] =>
      let r := eval vm_compute in (Z.eqb Sail.xlen 64) in
      change (Z.eqb Sail.xlen 64) with r
  end.

Local Ltac finish_ext_m_arm :=
  apply sail_run_bind_ret_some;
  repeat (change (ST.Defs.bind (ST.returnM ?x) ?k) with (k x); cbn beta iota);
  rewrite <- (app_nil_r [_]);
  eapply sail_run_bind;
  [ first
    [ eapply div_currentlyEnabled_Ext_M_run; eassumption
    | apply sail_run_or_boolM_true;
      eapply div_currentlyEnabled_Ext_M_run; eassumption
    | apply sail_run_and_boolM_true_left;
      eapply div_currentlyEnabled_Ext_M_run; eassumption
    | apply sail_run_and_boolM_true_left; apply sail_run_or_boolM_true;
      eapply div_currentlyEnabled_Ext_M_run; eassumption ]
  | constructor ].

Theorem sail_decode_div_run {S} (handle : effect_handler_on S)
    st1 st2 misa_val is_unsigned rs1 rs2 rd
    (Hread : handle _ (SI.RegRead (ST.R_bitvector_64 ST.misa) None) st1 =
      Some (misa_val, st2))
    (Hmisa : bv_extract 12 1 misa_val = Z_to_bv 1 1) :
  sail_run handle (Sail.ext_decode (encode_div is_unsigned rs1 rs2 rd))
    st1 (ST.DIV (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, is_unsigned)) st2
    [SI.IEvent (SI.RegRead (ST.R_bitvector_64 ST.misa) None) misa_val].
Proof.
  unfold encode_div.
  peel_div_prefix_and_slices.
  destruct is_unsigned; cbn [div_funct3];
    eval_ground_bool_subterm; cbn beta iota;
    apply sail_run_bind_ret_none; cbn beta iota;
    finish_ext_m_arm.
Qed.

Theorem sail_decode_rem_run {S} (handle : effect_handler_on S)
    st1 st2 misa_val is_unsigned rs1 rs2 rd
    (Hread : handle _ (SI.RegRead (ST.R_bitvector_64 ST.misa) None) st1 =
      Some (misa_val, st2))
    (Hmisa : bv_extract 12 1 misa_val = Z_to_bv 1 1) :
  sail_run handle (Sail.ext_decode (encode_rem is_unsigned rs1 rs2 rd))
    st1 (ST.REM (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, is_unsigned)) st2
    [SI.IEvent (SI.RegRead (ST.R_bitvector_64 ST.misa) None) misa_val].
Proof.
  unfold encode_rem.
  peel_div_prefix_and_slices.
  destruct is_unsigned; cbn [rem_funct3];
    eval_ground_bool_subterm; cbn beta iota;
    do 2 (apply sail_run_bind_ret_none; cbn beta iota);
    finish_ext_m_arm.
Qed.

Theorem sail_decode_divw_run {S} (handle : effect_handler_on S)
    st1 st2 misa_val is_unsigned rs1 rs2 rd
    (Hread : handle _ (SI.RegRead (ST.R_bitvector_64 ST.misa) None) st1 =
      Some (misa_val, st2))
    (Hmisa : bv_extract 12 1 misa_val = Z_to_bv 1 1) :
  sail_run handle (Sail.ext_decode (encode_divw is_unsigned rs1 rs2 rd))
    st1 (ST.DIVW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, is_unsigned)) st2
    [SI.IEvent (SI.RegRead (ST.R_bitvector_64 ST.misa) None) misa_val].
Proof.
  unfold encode_divw.
  peel_div_prefix_and_slices.
  destruct is_unsigned; cbn [div_funct3];
    eval_ground_bool_subterm; cbn beta iota;
    do 4 (apply sail_run_bind_ret_none; cbn beta iota);
    finish_ext_m_arm.
Qed.

Theorem sail_decode_remw_run {S} (handle : effect_handler_on S)
    st1 st2 misa_val is_unsigned rs1 rs2 rd
    (Hread : handle _ (SI.RegRead (ST.R_bitvector_64 ST.misa) None) st1 =
      Some (misa_val, st2))
    (Hmisa : bv_extract 12 1 misa_val = Z_to_bv 1 1) :
  sail_run handle (Sail.ext_decode (encode_remw is_unsigned rs1 rs2 rd))
    st1 (ST.REMW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, is_unsigned)) st2
    [SI.IEvent (SI.RegRead (ST.R_bitvector_64 ST.misa) None) misa_val].
Proof.
  unfold encode_remw.
  peel_div_prefix_and_slices.
  destruct is_unsigned; cbn [rem_funct3];
    eval_ground_bool_subterm; cbn beta iota;
    do 5 (apply sail_run_bind_ret_none; cbn beta iota);
    finish_ext_m_arm.
Qed.

(* ------------------------------------------------------------------ *)
(* Specialization to registers_and_ram_reads.                          *)
(* ------------------------------------------------------------------ *)

Section DivRegAndRam.
  Context (base size : Z) (ram : RamState) (s : ST.regstate)
          (Hmisa : bv_extract 12 1
            (ST.register_lookup (ST.R_bitvector_64 ST.misa) s) =
            Z_to_bv 1 1).

  Let div_tr_misa : list (SI.iEvent (fun _ => ST.exception)) :=
    [SI.IEvent (SI.RegRead (ST.R_bitvector_64 ST.misa) None)
       (ST.register_lookup (ST.R_bitvector_64 ST.misa) s)].

  Corollary sail_decode_div_ram is_unsigned rs1 rs2 rd :
    sail_run (registers_and_ram_reads base size)
      (Sail.ext_decode (encode_div is_unsigned rs1 rs2 rd))
      (s, ram)
      (ST.DIV (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, is_unsigned))
      (s, ram) div_tr_misa.
  Proof. eapply sail_decode_div_run; [reflexivity | exact Hmisa]. Qed.

  Corollary sail_decode_rem_ram is_unsigned rs1 rs2 rd :
    sail_run (registers_and_ram_reads base size)
      (Sail.ext_decode (encode_rem is_unsigned rs1 rs2 rd))
      (s, ram)
      (ST.REM (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, is_unsigned))
      (s, ram) div_tr_misa.
  Proof. eapply sail_decode_rem_run; [reflexivity | exact Hmisa]. Qed.

  Corollary sail_decode_divw_ram is_unsigned rs1 rs2 rd :
    sail_run (registers_and_ram_reads base size)
      (Sail.ext_decode (encode_divw is_unsigned rs1 rs2 rd))
      (s, ram)
      (ST.DIVW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, is_unsigned))
      (s, ram) div_tr_misa.
  Proof. eapply sail_decode_divw_run; [reflexivity | exact Hmisa]. Qed.

  Corollary sail_decode_remw_ram is_unsigned rs1 rs2 rd :
    sail_run (registers_and_ram_reads base size)
      (Sail.ext_decode (encode_remw is_unsigned rs1 rs2 rd))
      (s, ram)
      (ST.REMW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, is_unsigned))
      (s, ram) div_tr_misa.
  Proof. eapply sail_decode_remw_run; [reflexivity | exact Hmisa]. Qed.
End DivRegAndRam.

(* ------------------------------------------------------------------ *)
(* Active-path glue, mirroring the multiplication composition.         *)
(* ------------------------------------------------------------------ *)

Local Lemma div_strict_run_under_registers base size A (m : ST.M A) st v st' tr :
  sail_run (registers_and_ram_reads base size) m st v st' tr ->
  sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    m st v st' tr.
Proof.
  apply (sail_run_embed _ _ (fun x => x)).
  intros U oc [s ram] a p H. destruct oc; exact H.
Qed.

Local Lemma div_registered_ram_reads_run_sound base size A (m : ST.M A) st v st' tr :
  sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    m st v st' tr ->
  bus_txns_step (ram_bus_step base size) (ram_reads base size tr) (snd st) (snd st').
Proof.
  intro Hrun.
  assert (Hstrict : sail_run (registers_and_ram_reads base size) m st v st' tr).
  { apply (sail_run_embed
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      (registers_and_ram_reads base size) (fun x => x)); [|exact Hrun].
    intros U oc [s ram] a p H. destruct oc; exact H. }
  exact (proj1 (registers_and_ram_reads_sound _ _ _ _ _ _ _ _ Hstrict)).
Qed.

Definition active_div_body_state h s c rd :=
  sail_xwrite (put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4)) rd
    (div_value c h).

Definition active_div_instruction_info s word c rd reentrant : ST.instr_info :=
  let ins := sail_div c rd in
  {| ST.instr_info_fetch_privilege := ST.register_lookup sail_priv_reg s;
     ST.instr_info_fetch_trigger_reentrance := reentrant;
     ST.instr_info_fetched_instruction := ins;
     ST.instr_info_executed_instruction := Some ins;
     ST.instr_info_instbits := @Sail.zero_extend' 32 32 word;
     ST.instr_info_compressed := false |}.

Local Lemma active_div_body_lookup q h s c rd :
  ST.register_beq q sail_nextpc_reg = false ->
  (forall x, sail_xreg rd = Some x ->
    ST.register_beq q (ST.R_bitvector_64 x) = false) ->
  ST.register_lookup q (active_div_body_state h s c rd) =
    ST.register_lookup q s.
Proof.
  intros Hpc Hx. unfold active_div_body_state, put_sail_nextpc.
  rewrite sail_xwrite_lookup_other by exact Hx.
  now apply register_lookup_set_other.
Qed.

Local Ltac solve_active_div_frame :=
  first [reflexivity |
    let x := fresh "x" in let Hord := fresh "Hord" in
    intros x Hord; apply sail_xreg_ordinal_range in Hord;
    cbn [sail_mtime_reg sail_mcycle_reg sail_minstret_reg
         sail_minstret_increment_reg sail_mcountinhibit_reg sail_priv_reg
         ST.register_beq];
    first [reflexivity |
      apply Z.eqb_neq;
      lazymatch goal with
      | |- ?dst <> ?ord =>
        let n := eval vm_compute in dst in change (n <> ord); lia
      end]].

Local Lemma pending_trigger_disabled_div p :
  Sail.find_highest_priority_pending_trigger p = ST.returnM None.
Proof.
  unfold Sail.find_highest_priority_pending_trigger.
  rewrite SailPostlude.sail_sdtrig_disabled. reflexivity.
Qed.

Local Lemma memory_trigger_disabled_div p payload gva :
  Sail.match_memory_trigger_before p payload gva = ST.returnM None.
Proof.
  unfold Sail.match_memory_trigger_before.
  rewrite SailPostlude.sail_sdtrig_disabled. reflexivity.
Qed.

Local Ltac div_active_step H :=
  eapply run_lift_then_catch; [intros; reflexivity | exact H | cbn beta iota zeta].

Local Ltac div_active_reg :=
  eapply run_lift_then_catch; [intros; reflexivity |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Theorem sail_run_hart_active_div base size h s ram step_no word c rd reentrant
    t_irq t_reenter t_fetch t_decode :
  R_xregs h s ->
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_Base word) (s, ram) t_fetch ->
  sail_run (registers_and_ram_reads base size) (Sail.ext_decode word)
    (s, ram) (sail_div c rd) (s, ram) t_decode ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute (ST.Retire_Success tt,
       active_div_instruction_info s word c rd reentrant))
    (active_div_body_state h s c rd, ram) tr.
Proof.
  intros Hx Hirq Hreenter Hfetch Hdecode Help.
  set (s_pre := put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4)).
  assert (Hx_pre : R_xregs h s_pre).
  { intro r. unfold s_pre. rewrite nextpc_write_preserves_xread. apply Hx. }
  destruct (execute_div_body reject_effects c h s_pre rd Hx_pre)
    as [tex Hexec].
  pose proof (register_run_embeds_into_ram_reads base size ram
    _ _ _ _ _ _ Hexec) as Hexec'.
  destruct (sail_run_hart_active_from_decode_run base size s ram step_no word
    (sail_div c rd) reentrant t_irq t_reenter t_fetch t_decode
    (active_div_body_state h s c rd) tex
    Hirq Hreenter Hfetch Help Hdecode Hexec') as [tr Hrun].
  now exists tr.
Qed.

(* The matching-fetch macro for the decoded DIV/REM family.  It follows the
   same actual [run_hart_active]/[try_step] path as the MUL composition. *)
Theorem div_macro_from_matching_fetch `{FloatOps} cfg irqs mtime h s s_irq
    base size ram step_no exit_wait word c rd txns tlb ic reentrant
    t_update t_irq t_reenter t_fetch t_decode :
  R_pc h s_irq ->
  R_xregs h s_irq ->
  R_counters (hart_csr h) s_irq ->
  R_counter_inhibit (hart_csr h) s_irq ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s_irq = ('b"0") ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk 4 word (Some (vm_div_instr c rd)) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  sail_run (registers_and_ram_reads base size)
    (Sail.update_mip tt) (s, ram) tt (s_irq, ram) t_update ->
  let s0 := sample_retirement_state s_irq in
  let p := ST.register_lookup sail_priv_reg s0 in
  sail_run (registers_and_ram_reads base size) (Sail.ext_decode word)
    (s0, ram) (sail_div c rd) (s0, ram) t_decode ->
  sail_run (registers_and_ram_reads base size) (Sail.dispatchInterrupt p)
    (s0, ram) None (s0, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint p)
    (s0, ram) reentrant (s0, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_Base word) (s0, ram) t_fetch ->
  let h' := retire_div h c rd tlb ic 4 in
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s_irq) 1.
Proof.
  intros Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help Hempty Hw Hint Hf Hb
    Hupdate s0 p Hdecode Hdispatch Hreenter Hfetch h'.
  assert (Hx0 : R_xregs h s0).
  { intro r. unfold s0. rewrite sample_retirement_preserves_xread. apply Hx. }
  assert (Help0 : ST.register_lookup (ST.R_bitvector_1 ST.elp) s0 = ('b"0")).
  { unfold s0. now rewrite sample_retirement_lookup_other by reflexivity. }
  set (s_pre := put_sail_nextpc s0 (@add_vec_int 64 (sail_pc s0) 4)).
  assert (Hx_pre : R_xregs h s_pre).
  { intro r. unfold s_pre. rewrite nextpc_write_preserves_xread. apply Hx0. }
  assert (Hnext : sail_nextpc s_pre = bv_add_Z (hart_pc h) 4).
  { unfold R_pc in Hpc. unfold s_pre. rewrite sail_nextpc_put_nextpc.
    assert (Hs_pc : sail_pc s0 = sail_pc s_irq).
    { unfold s0, sail_pc.
      apply (sample_retirement_lookup_other sail_pc_reg). reflexivity. }
    rewrite Hs_pc, <- Hpc.
    change (bv_add (hart_pc h) (Z_to_bv 64 4) =
      bv_add_Z (hart_pc h) 4).
    apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity. }
  destruct (decoded_div_hart_and_sail_exact cfg irqs mtime reject_effects h
    s_pre c rd txns 4 word tlb ic base size ram
    Hx_pre Hnext Hempty Hw Hint Hf Hb) as (unused & Hmacro & _).
  set (s_body := active_div_body_state h s0 c rd) in *.
  assert (Hbody_pc : sail_nextpc s_body = hart_pc h').
  { unfold s_body, active_div_body_state. fold s_pre.
    rewrite xwrite_preserves_sail_nextpc, Hnext. reflexivity. }
  assert (Hbody_x : R_xregs h' s_body).
  { pose proof (R_xregs_write h s_pre rd (div_value c h) Hx_pre) as Hr.
    intro r. unfold s_body, active_div_body_state.
    fold s_pre. rewrite <- (Hr r).
    unfold h', retire_div, read_xreg, write_xreg.
    destruct (decidable.bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hactive_body : ST.register_lookup
      SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt).
  { unfold s_body, s0. now rewrite active_div_body_lookup,
      sample_retirement_lookup_other by solve_active_div_frame. }
  assert (Hnone_body : ST.register_lookup
      SailPostlude.sail_written_trigger_index_reg s_body = None).
  { unfold s_body, s0. now rewrite active_div_body_lookup,
      sample_retirement_lookup_other by solve_active_div_frame. }
  assert (Hc_body : R_counters (hart_csr h) s_body).
  { unfold R_counters, s_body, s0. destruct Hc as [Hcyc Hinst].
    split; rewrite active_div_body_lookup,
      sample_retirement_lookup_other by solve_active_div_frame;
      assumption. }
  assert (Hcy_body : clock_gate s_body
      (ST.register_lookup sail_priv_reg s_body) =
      negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
  { unfold s_body, s0, clock_gate.
    rewrite !active_div_body_lookup, !sample_retirement_lookup_other by
      solve_active_div_frame.
    exact (clock_gate_agrees (hart_csr h) s_irq
      (ST.register_lookup sail_priv_reg s_irq) Hinh Hcy). }
  assert (Hir_body : ST.register_lookup sail_minstret_increment_reg s_body =
      negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2)).
  { unfold s_body, s0. rewrite active_div_body_lookup by
      solve_active_div_frame.
    rewrite sample_retirement_latch. now apply retire_gate_agrees. }
  assert (Hcsr : hart_csr h' = bump_counters true (hart_csr h)).
  { unfold h', retire_div, retire_to, write_xreg.
    destruct (decidable.bool_decide (bv_unsigned rd = 0)); reflexivity. }
  destruct (sail_run_hart_active_div base size h s0 ram step_no word c rd
    reentrant t_irq t_reenter t_fetch t_decode Hx0
    Hdispatch Hreenter Hfetch Hdecode Help0) as [ta Hbody].
  destruct (sail_macro_retired_boundary_from_active
    (with_plain_ram_reads base size reject_effects) step_no exit_wait
    s ram s_irq s_body (active_div_instruction_info s0 word c rd reentrant)
    t_update ta (hart_csr h) _ _ h'
    (div_strict_run_under_registers base size _ _ _ _ _ _ Hupdate) Hactive
    (div_strict_run_under_registers base size _ _ _ _ _ _ Hbody)
    Hactive_body Hnone_body Hbody_pc Hbody_x Hc_body Hcy_body Hir_body Hcsr)
    as (s' & tr & Hsail & HP & HX & HC & HT).
  unfold s_body, s0 in HT.
  rewrite active_div_body_lookup, sample_retirement_lookup_other in HT by
    solve_active_div_frame.
  exists s', tr. split; [exact Hmacro |]. split; [exact Hsail |].
  split; [|exact (conj HP (conj HX (conj HC HT)))].
  exact (div_registered_ram_reads_run_sound base size _ _ _ _ _ _ Hsail).
Qed.

(* ------------------------------------------------------------------ *)
(* Fully discharged symbolic DIV/REM macros.                           *)
(* ------------------------------------------------------------------ *)

Local Lemma div_quiescent_irq_xread s r :
  sail_xread (quiescent_irq_state s) r = sail_xread s r.
Proof.
  unfold sail_xread. destruct (sail_xreg r) as [x|] eqn:Hx; [|reflexivity].
  apply sail_xreg_ordinal_range in Hx.
  unfold quiescent_irq_state.
  rewrite SailIrqUpdate.update_mip_state_lookup_other; [reflexivity |].
  cbn [SailIrqUpdate.r_mip ST.register_beq]. apply Z.eqb_neq.
  lazymatch goal with
  | |- ?ord <> ?dst =>
    let n := eval vm_compute in dst in change (ord <> n); lia
  end.
Qed.

Local Lemma div_quiescent_irq_preserves_opimm_state h s :
  R_opimm_initial h s -> R_opimm_initial h (quiescent_irq_state s).
Proof.
  intros [Hp Hx Hc Hinh Hcy Hir Ha Ht Hl].
  constructor.
  - unfold R_pc, sail_pc, quiescent_irq_state in *.
    now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - intro r. rewrite div_quiescent_irq_xread. apply Hx.
  - unfold R_counters, quiescent_irq_state in *.
    now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold R_counter_inhibit, quiescent_irq_state in *.
    now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state;
      now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state;
      now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state;
      now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state;
      now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state;
      now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
Qed.

Local Lemma div_bare_fetch_profile_setup s pc r :
  sail_bare_fetch_profile s pc r ->
  sail_bare_fetch_profile (sample_retirement_state (quiescent_irq_state s)) pc r.
Proof.
  intros [Hpriv Hclint Hsig Hhtif Hmatch Hexec Hpmp].
  constructor;
    unfold quiescent_irq_state;
    rewrite ?sample_retirement_lookup_other,
      ?SailIrqUpdate.update_mip_state_lookup_other by reflexivity;
    assumption.
Qed.

Local Lemma div_aligned4_bit0 (pc : word64) :
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_bit pc 0 = false.
Proof.
  intro Hrem.
  assert (Hmod : bv_unsigned pc mod 4 = 0).
  { rewrite Z.rem_mod_nonneg in Hrem
      by (pose proof (bv_unsigned_in_range 64 pc); lia). exact Hrem. }
  unfold bv_bit. cbn [Z.of_N].
  rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 2 0) by lia.
  change (2 ^ 2) with 4. rewrite Hmod. reflexivity.
Qed.

Local Lemma div_not_compressed_low2 ram pc :
  is_compressed (ram_half ram pc) = false ->
  bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3.
Proof.
  intro Hnc. unfold is_compressed in Hnc.
  rewrite Bool.negb_false_iff, bool_decide_eq_true in Hnc.
  unfold ram_word32. rewrite (extract_concat_low 16 16) by lia.
  apply bv_eq. exact Hnc.
Qed.

Local Lemma div_misa_M_true_of_extract (v : mword 64) :
  bv_extract 12 1 v = Z_to_bv 1 1 ->
  @eq_vec 1 (Sail._get_Misa_M v) ('b"1") = true.
Proof.
  intro H. rewrite div_misa_M_bit, H. vm_compute. reflexivity.
Qed.

Theorem decoded_div_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (c : DecodedDiv) (rd : reg_id)
    (r : ST.PMA_Region) (wordv : word32) :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  is_compressed (ram_half ram pc) = false ->
  ram_word32 ram pc = wordv ->
  decode32 wordv = Some (vm_div_instr c rd) ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  sail_bare_fetch_profile s pc r ->
  (exists td, let s0 := sample_retirement_state (quiescent_irq_state s) in
    sail_run (registers_and_ram_reads base size) (Sail.ext_decode wordv)
      (s0, ram) (sail_div c rd) (s0, ram) td) ->
  exists ic s' tr,
    let h' := retire_div h c rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hwait Hint pc hi Hnc Hword Hvm Hrem Hbare
    Hp0 Hp1 Hr4 Hr2 Hhi Hprof Hdecode.
  subst wordv.
  pose proof (div_bare_fetch_profile_setup s pc r Hprof) as Hprof0.
  destruct Hprof0 as [Hpriv Hclint Hsig Hhtif Hmatch Hexec Hpmp].
  set (s_irq := quiescent_irq_state s).
  set (s0 := sample_retirement_state s_irq).
  assert (Hpc0 : sail_pc s0 = pc).
  { destruct Hinit as [Hpc _]. unfold R_pc in Hpc.
    unfold s0, s_irq, quiescent_irq_state, sail_pc.
    rewrite sample_retirement_lookup_other,
      SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
    symmetry. exact Hpc. }
  assert (Hfetch : exists tf, sail_run (registers_and_ram_reads base size)
    (Sail.fetch tt) (s0, ram) (ST.F_Base (ram_word32 ram pc)) (s0, ram) tf).
  { assert (Hlow : bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3)
      by (apply div_not_compressed_low2; exact Hnc).
    pose proof (sail_fetch_base_bare_machine base size s0 ram r) as Hfb.
    rewrite Hpc0 in Hfb.
    destruct (Hfb Hpriv Hr4 Hrem Hclint Hsig Hhtif Hmatch Hexec Hpmp Hlow)
      as [tf Htf].
    exists tf. exact Htf. }
  destruct Hfetch as [tf Hfetch].
  destruct Hdecode as [td Hdecode].
  pose proof Hinit as Hinit_saved.
  destruct Hinit as [Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help].
  destruct Hirq as [Hmip Hmie Hmsip Hsig0 Htm Hstce].
  destruct (SailIrqUpdate.update_mip_no_irq reject_effects s
    Hmip Hmsip Hsig0 Htm Hstce) as [tu Hu].
  pose proof (register_run_embeds_into_ram_reads base size ram
    _ _ _ _ _ _ Hu) as Hu'.
  set (p := ST.register_lookup sail_priv_reg s0).
  assert (Hmie0 : ST.register_lookup SailIrqUpdate.r_mie s0 =
    SailIrqUpdate.sail_zero64).
  { unfold s0, s_irq, quiescent_irq_state.
    now rewrite sample_retirement_lookup_other,
      SailIrqUpdate.update_mip_state_lookup_other by reflexivity. }
  destruct (SailIrqUpdate.dispatchInterrupt_quiescent_machine_runs base size
    s0 ram p Hmie0) as [ti Hi].
  destruct (SailIrqUpdate.prevent_reentrance_breakpoint_runs_ram base size
    s0 ram p) as [te He].
  destruct (fetch32_bare_ram cfg h ram base size
    (div_aligned4_bit0 pc Hrem) Hnc Hbare Hp0 Hp1 Hr2 Hhi) as (ic & Hf & Hb).
  unfold pc in Hvm.
  rewrite Hvm in Hf.
  destruct (div_quiescent_irq_preserves_opimm_state h s Hinit_saved)
    as [Hpc_i Hx_i Hc_i Hinh_i Hcy_i Hir_i Hactive_i Hnone_i Help_i].
  destruct (div_macro_from_matching_fetch cfg irqs mtime h s s_irq
    base size ram step_no exit_wait (ram_word32 ram pc) c rd (fetch32_txns ram pc)
    (hart_tlb h) ic false tu ti te tf td
    Hpc_i Hx_i Hc_i Hinh_i Hcy_i Hir_i Hactive_i Hnone_i Help_i Hempty Hwait
    Hint Hf Hb Hu' Hdecode Hi He Hfetch)
    as (s' & tr & Hhm & Hsm & Hram & Hp' & Hx' & Hc' & Htm').
  unfold s_irq, quiescent_irq_state in Htm'.
  rewrite SailIrqUpdate.update_mip_state_lookup_other in Htm' by reflexivity.
  exists ic, s', tr. cbv zeta.
  exact (conj Hhm (conj Hsm (conj Hram (conj Hp' (conj Hx' (conj Hc' Htm')))))).
Qed.

(* ------------------------------------------------------------------ *)
(* Symbolic 64-bit DIV / DIVU / REM / REMU.                            *)
(* ------------------------------------------------------------------ *)

Definition div_word64 (is_rem is_unsigned : bool)
    (rs1 rs2 rd : reg_id) : word32 :=
  if is_rem then encode_rem is_unsigned rs1 rs2 rd
  else encode_div is_unsigned rs1 rs2 rd.

Definition div_c64 (is_rem is_unsigned : bool) (rs1 rs2 : reg_id) : DecodedDiv :=
  if is_rem then DRem is_unsigned rs1 rs2 else DDiv is_unsigned rs1 rs2.

Theorem div_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (is_rem is_unsigned : bool)
    (rs1 rs2 rd : reg_id) r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := div_word64 is_rem is_unsigned rs1 rs2 rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  bv_extract 12 1 (ST.register_lookup (ST.R_bitvector_64 ST.misa) s) =
    Z_to_bv 1 1 ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let c := div_c64 is_rem is_unsigned rs1 rs2 in
    let h' := retire_div h c rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hwait Hint pc hi word Hword Hrem Hbare Hp0 Hp1
    Hr4 Hr2 Hhi Hmisa Hprof.
  set (c := div_c64 is_rem is_unsigned rs1 rs2).
  assert (Hnc : is_compressed (ram_half ram pc) = false).
  { apply ram_word32_not_compressed. rewrite Hword.
    destruct is_rem; [apply encode_rem_low_two | apply encode_div_low_two]. }
  assert (Hvm : decode32 word = Some (vm_div_instr c rd)).
  { change (decode32 (div_word64 is_rem is_unsigned rs1 rs2 rd) =
      Some (vm_div_instr (div_c64 is_rem is_unsigned rs1 rs2) rd)).
    unfold div_word64, div_c64.
    destruct is_rem; destruct is_unsigned;
      [ exact (vm_decode_rem true rs1 rs2 rd)
      | exact (vm_decode_rem false rs1 rs2 rd)
      | exact (vm_decode_div true rs1 rs2 rd)
      | exact (vm_decode_div false rs1 rs2 rd) ]. }
  assert (Hdec : exists td,
    let s0 := sample_retirement_state (quiescent_irq_state s) in
    sail_run (registers_and_ram_reads base size) (Sail.ext_decode word)
      (s0, ram) (sail_div c rd) (s0, ram) td).
  { change (exists td,
      let s0 := sample_retirement_state (quiescent_irq_state s) in
      sail_run (registers_and_ram_reads base size)
        (Sail.ext_decode (div_word64 is_rem is_unsigned rs1 rs2 rd))
        (s0, ram) (sail_div (div_c64 is_rem is_unsigned rs1 rs2) rd)
        (s0, ram) td).
    unfold div_word64, div_c64.
    assert (Hmisa0 : bv_extract 12 1
      (ST.register_lookup (ST.R_bitvector_64 ST.misa)
        (sample_retirement_state (quiescent_irq_state s))) = Z_to_bv 1 1).
    { unfold quiescent_irq_state.
      rewrite sample_retirement_lookup_other,
        SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
      exact Hmisa. }
    destruct is_rem; destruct is_unsigned; cbn [sail_div];
      [ eexists; eapply sail_decode_rem_ram; [exact Hmisa0]
      | eexists; eapply sail_decode_rem_ram; [exact Hmisa0]
      | eexists; eapply sail_decode_div_ram; [exact Hmisa0]
      | eexists; eapply sail_decode_div_ram; [exact Hmisa0] ]. }
  eapply (decoded_div_bare_quiescent_macro_full cfg irqs mtime h s
    base size ram step_no exit_wait c rd r word
    Hinit Hirq Hempty Hwait Hint Hnc Hword Hvm Hrem Hbare Hp0 Hp1
    Hr4 Hr2 Hhi Hprof Hdec).
Qed.

(* ------------------------------------------------------------------ *)
(* Symbolic word DIVW / DIVUW / REMW / REMUW.                          *)
(* ------------------------------------------------------------------ *)

Definition div_word32 (is_rem is_unsigned : bool)
    (rs1 rs2 rd : reg_id) : word32 :=
  if is_rem then encode_remw is_unsigned rs1 rs2 rd
  else encode_divw is_unsigned rs1 rs2 rd.

Definition div_c32 (is_rem is_unsigned : bool) (rs1 rs2 : reg_id) : DecodedDiv :=
  if is_rem then DRemW is_unsigned rs1 rs2 else DDivW is_unsigned rs1 rs2.

Theorem divw_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (is_rem is_unsigned : bool)
    (rs1 rs2 rd : reg_id) r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := div_word32 is_rem is_unsigned rs1 rs2 rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  bv_extract 12 1 (ST.register_lookup (ST.R_bitvector_64 ST.misa) s) =
    Z_to_bv 1 1 ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let c := div_c32 is_rem is_unsigned rs1 rs2 in
    let h' := retire_div h c rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hwait Hint pc hi word Hword Hrem Hbare Hp0 Hp1
    Hr4 Hr2 Hhi Hmisa Hprof.
  set (c := div_c32 is_rem is_unsigned rs1 rs2).
  assert (Hnc : is_compressed (ram_half ram pc) = false).
  { apply ram_word32_not_compressed. rewrite Hword.
    destruct is_rem; [apply encode_remw_low_two | apply encode_divw_low_two]. }
  assert (Hvm : decode32 word = Some (vm_div_instr c rd)).
  { change (decode32 (div_word32 is_rem is_unsigned rs1 rs2 rd) =
      Some (vm_div_instr (div_c32 is_rem is_unsigned rs1 rs2) rd)).
    unfold div_word32, div_c32.
    destruct is_rem; destruct is_unsigned;
      [ exact (vm_decode_remw true rs1 rs2 rd)
      | exact (vm_decode_remw false rs1 rs2 rd)
      | exact (vm_decode_divw true rs1 rs2 rd)
      | exact (vm_decode_divw false rs1 rs2 rd) ]. }
  assert (Hdec : exists td,
    let s0 := sample_retirement_state (quiescent_irq_state s) in
    sail_run (registers_and_ram_reads base size) (Sail.ext_decode word)
      (s0, ram) (sail_div c rd) (s0, ram) td).
  { change (exists td,
      let s0 := sample_retirement_state (quiescent_irq_state s) in
      sail_run (registers_and_ram_reads base size)
        (Sail.ext_decode (div_word32 is_rem is_unsigned rs1 rs2 rd))
        (s0, ram) (sail_div (div_c32 is_rem is_unsigned rs1 rs2) rd)
        (s0, ram) td).
    unfold div_word32, div_c32.
    assert (Hmisa0 : bv_extract 12 1
      (ST.register_lookup (ST.R_bitvector_64 ST.misa)
        (sample_retirement_state (quiescent_irq_state s))) = Z_to_bv 1 1).
    { unfold quiescent_irq_state.
      rewrite sample_retirement_lookup_other,
        SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
      exact Hmisa. }
    destruct is_rem; destruct is_unsigned; cbn [sail_div];
      [ eexists; eapply sail_decode_remw_ram; [exact Hmisa0]
      | eexists; eapply sail_decode_remw_ram; [exact Hmisa0]
      | eexists; eapply sail_decode_divw_ram; [exact Hmisa0]
      | eexists; eapply sail_decode_divw_ram; [exact Hmisa0] ]. }
  eapply (decoded_div_bare_quiescent_macro_full cfg irqs mtime h s
    base size ram step_no exit_wait c rd r word
    Hinit Hirq Hempty Hwait Hint Hnc Hword Hvm Hrem Hbare Hp0 Hp1
    Hr4 Hr2 Hhi Hprof Hdec).
Qed.

(* ------------------------------------------------------------------ *)
(* Step-level corollaries from [R_bare_boundary].                      *)
(* ------------------------------------------------------------------ *)

Corollary div_bare_step `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (is_rem is_unsigned : bool)
    (rs1 rs2 rd : reg_id) r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := div_word64 is_rem is_unsigned rs1 rs2 rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  bv_extract 12 1 (ST.register_lookup (ST.R_bitvector_64 ST.misa) s) =
    Z_to_bv 1 1 ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let c := div_c64 is_rem is_unsigned rs1 rs2 in
    let h' := retire_div h c rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hbare Hsel pc hi word Hword Hrem Hbaref Hp0 Hp1 Hr4 Hr2 Hhi
    Hmisa Hprof.
  pose proof (R_bare_boundary_opimm_initial h s Hbare) as Hinit.
  pose proof (R_bare_boundary_irqs_quiescent h s Hbare) as Hirq.
  pose proof (R_hart_sbuf_nil h s (R_bare_boundary_hart h s Hbare)) as Hempty.
  pose proof (R_bare_boundary_wait h s Hbare) as Hwait.
  apply (div_bare_quiescent_macro_full cfg irqs mtime h s base size ram
    step_no exit_wait is_rem is_unsigned rs1 rs2 rd r
    Hinit Hirq Hempty Hwait Hsel);
    assumption.
Qed.

Corollary divw_bare_step `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (is_rem is_unsigned : bool)
    (rs1 rs2 rd : reg_id) r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := div_word32 is_rem is_unsigned rs1 rs2 rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  bv_extract 12 1 (ST.register_lookup (ST.R_bitvector_64 ST.misa) s) =
    Z_to_bv 1 1 ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let c := div_c32 is_rem is_unsigned rs1 rs2 in
    let h' := retire_div h c rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hbare Hsel pc hi word Hword Hrem Hbaref Hp0 Hp1 Hr4 Hr2 Hhi
    Hmisa Hprof.
  pose proof (R_bare_boundary_opimm_initial h s Hbare) as Hinit.
  pose proof (R_bare_boundary_irqs_quiescent h s Hbare) as Hirq.
  pose proof (R_hart_sbuf_nil h s (R_bare_boundary_hart h s Hbare)) as Hempty.
  pose proof (R_bare_boundary_wait h s Hbare) as Hwait.
  apply (divw_bare_quiescent_macro_full cfg irqs mtime h s base size ram
    step_no exit_wait is_rem is_unsigned rs1 rs2 rd r
    Hinit Hirq Hempty Hwait Hsel);
    assumption.
Qed.

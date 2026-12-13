From Stdlib Require Import ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailWordOps Bitfield ExecEquiv_Op.

Open Scope Z_scope.

Definition rop_funct3 op : bv 3 :=
  Z_to_bv 3 (match op with
  | ST.ADD | ST.SUB => 0 | ST.SLL => 1 | ST.SLT => 2 | ST.SLTU => 3
  | ST.XOR => 4 | ST.SRL | ST.SRA => 5 | ST.OR => 6 | ST.AND => 7
  end).

Definition rop_funct7 op : bv 7 :=
  Z_to_bv 7 (match op with ST.SUB | ST.SRA => 0x20 | _ => 0 end).

Definition encode_op op (rs1 rs2 rd : reg_id) : word32 :=
  bv_concat 32 (rop_funct7 op)
    (bv_concat 25 rs2 (bv_concat 20 rs1 (bv_concat 15 (rop_funct3 op)
      (bv_concat 12 rd (Z_to_bv 7 0x33))))).

Local Ltac low_concat n m := rewrite (extract_concat_low n m) by lia.
Local Ltac high_concat n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma encode_op_opcode op rs1 rs2 rd :
  bv_extract 0 7 (encode_op op rs1 rs2 rd) = Z_to_bv 7 0x33.
Proof.
  unfold encode_op. low_concat 7%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply extract_all.
Qed.

Local Lemma reg_decoding_matches (r : reg_id) : Sail.encdec_reg_backwards_matches r = true.
Proof. reflexivity. Qed.

Local Lemma reg_decoding_id (r : reg_id) :
  Sail.encdec_reg_backwards r = ST.returnM (ST.Regidx r).
Proof.
  unfold Sail.encdec_reg_backwards. cbn [Sail.base_E_enabled Sail.regidx_bit_width].
  change (ST.returnM (ST.Regidx (TypeCasts.autocast (T := Values.mword)
    (@subrange_vec_dec 5 r 4 0))) = ST.returnM (ST.Regidx r)).
  now rewrite TypeCasts.autocast_refl, (sail_low5 5), extract_all.
Qed.

Lemma encode_op_rd op rs1 rs2 rd :
  bv_extract 7 5 (encode_op op rs1 rs2 rd) = rd.
Proof.
  unfold encode_op. low_concat 7%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. low_concat 3%N 12%N. high_concat 5%N 7%N.
Qed.

Lemma encode_op_funct3 op rs1 rs2 rd :
  bv_extract 12 3 (encode_op op rs1 rs2 rd) = rop_funct3 op.
Proof.
  unfold encode_op. low_concat 7%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. high_concat 3%N 12%N.
Qed.

Lemma encode_op_rs1 op rs1 rs2 rd :
  bv_extract 15 5 (encode_op op rs1 rs2 rd) = rs1.
Proof.
  unfold encode_op. low_concat 7%N 25%N. low_concat 5%N 20%N.
  high_concat 5%N 15%N.
Qed.

Lemma encode_op_rs2 op rs1 rs2 rd :
  bv_extract 20 5 (encode_op op rs1 rs2 rd) = rs2.
Proof. unfold encode_op. low_concat 7%N 25%N. high_concat 5%N 20%N. Qed.

Lemma encode_op_funct7 op rs1 rs2 rd :
  bv_extract 25 7 (encode_op op rs1 rs2 rd) = rop_funct7 op.
Proof. unfold encode_op. high_concat 7%N 25%N. Qed.

Theorem vm_decode_op op rs1 rs2 rd :
  decode32 (encode_op op rs1 rs2 rd) = Some (I_Op (vm_rop op) rd rs1 rs2).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_op_opcode.
  change (bv_unsigned (Z_to_bv 7 0x33)) with 0x33.
  cbn iota.
  rewrite encode_op_funct7, encode_op_funct3, encode_op_rd, encode_op_rs1, encode_op_rs2.
  destruct op; reflexivity.
Qed.

Local Lemma reg_encoding_id (r : reg_id) :
  Sail.encdec_reg_forwards (ST.Regidx r) = r.
Proof.
  change (bv_zero_extend 5 r = r).
  apply bv_eq. now rewrite bv_zero_extend_unsigned by lia.
Qed.

Theorem sail_encode_op op rs1 rs2 rd :
  Sail.encdec_forwards (ST.RTYPE (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, op)) =
    ST.returnM (encode_op op rs1 rs2 rd).
Proof.
  destruct op; unfold Sail.encdec_forwards; cbn iota;
    rewrite !reg_encoding_id; reflexivity.
Qed.

Local Lemma op_not_zicbop op rs1 rs2 rd :
  @eq_vec 15 (@subrange_vec_dec 32 (encode_op op rs1 rs2 rd) 14 0)
    (Z_to_bv 15 0x6013) = false.
Proof.
  apply eq_vec_false_iff. rewrite (sail_low15 32).
  unfold encode_op. low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N.
  rewrite extract_all. intro He. apply (f_equal (bv_extract 0 7)) in He.
  rewrite (extract_concat_low 3 12), (extract_concat_low 5 7) in He by lia.
  rewrite extract_all in He. apply (f_equal bv_unsigned) in He. discriminate He.
Qed.

Local Lemma ntl_disabled : Sail.currentlyEnabled ST.Ext_Zihintntl = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Local Lemma pause_disabled : Sail.currentlyEnabled ST.Ext_Zihintpause = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Local Lemma lp_disabled : Sail.currentlyEnabled ST.Ext_Zicfilp = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Local Lemma ntl_decode_succeeds (code : bv 5) :
  Sail.encdec_ntl_backwards_matches code = true ->
  exists op, Sail.encdec_ntl_backwards code = ST.returnM op.
Proof.
  unfold Sail.encdec_ntl_backwards_matches, Sail.encdec_ntl_backwards.
  cbn zeta. intros Hmatch.
  repeat match type of Hmatch with
  | context [if ?c then _ else _] => destruct c
  end; try discriminate Hmatch; eexists; reflexivity.
Qed.

(* ADD x0,x0,rs2 overlaps NTL encodings. Match alone is not sufficient:
   the disabled hint must actually fall through in the generated monad. *)
Local Lemma skip_disabled_ntl (code : bv 5) matches :
  (if (Sail.encdec_ntl_backwards_matches code && matches)%bool then
    ST.Defs.bind (Sail.encdec_ntl_backwards code) (fun op =>
      ST.Defs.bind (Sail.currentlyEnabled ST.Ext_Zihintntl) (fun enabled =>
        ST.returnM (if enabled then Some (ST.NTL op) else None)))
   else ST.returnM None) = ST.returnM None.
Proof.
  rewrite ntl_disabled.
  destruct (Sail.encdec_ntl_backwards_matches code) eqn:H; [|reflexivity].
  destruct matches; [|reflexivity].
  destruct (ntl_decode_succeeds code H) as [op ->]. reflexivity.
Qed.

Local Lemma bind_return {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.

Local Lemma and_boolM_false (m : ST.M bool) :
  ST.Defs.and_boolM (ST.returnM false) m = ST.returnM false.
Proof. reflexivity. Qed.

Local Ltac reduce_return := rewrite bind_return at 1; cbn beta iota zeta.

Local Ltac select_op_guard flag solve_guard :=
  lazymatch goal with
  | |- ?bind (if ?test then _ else _) _ = _ =>
    let Htest := fresh in
    assert (Htest : test = flag) by solve_guard;
    rewrite Htest at 1; clear Htest; cbn beta iota zeta
  end.

Local Ltac simplify_opcode :=
  rewrite (sail_low7 32), encode_op_opcode;
  match goal with
  | |- context [@eq_vec ?width ?opcode ?literal] =>
    let n := eval compute in width in constr_eq n 7%Z;
    let flag := eval vm_compute in (@eq_vec width opcode literal) in
    let H := fresh in
    assert (H : @eq_vec width opcode literal = flag) by (vm_compute; reflexivity);
    rewrite H; try rewrite !Bool.andb_false_r
  end.

Local Ltac solve_rtype_guard :=
  rewrite (sail_low7 32), encode_op_opcode,
    sail_slice_funct3, sail_slice_funct7, encode_op_funct3, encode_op_funct7,
    !reg_decoding_matches; vm_compute; reflexivity.

Local Ltac finish_rtype :=
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = ST.returnM ?ins =>
    let H := fresh in
    assert (H : body = ST.returnM (Some ins)) by
      (rewrite sail_slice_rs2, sail_slice_rs1, sail_slice_rd,
         encode_op_rs2, encode_op_rs1, encode_op_rd, !reg_decoding_id; reflexivity);
    rewrite H at 1; reflexivity
  end.

(* Split off one RTYPE arm at a time. Destructing the operation while the
   generated continuation is still present makes many copies of it. *)
Local Ltac select_rtype_arm op wanted :=
  let flag := constr:(ST.rop_beq op wanted) in
  select_op_guard flag ltac:(destruct op; solve_rtype_guard);
  let Heq := fresh in
  destruct (ST.rop_beq op wanted) eqn:Heq;
    [ apply ST.rop_beq_iff in Heq; subst op; cbn beta iota zeta; finish_rtype
    | cbn beta iota zeta; reduce_return ].

Theorem sail_decode_op op rs1 rs2 rd :
  Sail.ext_decode (encode_op op rs1 rs2 rd) =
    ST.returnM (ST.RTYPE (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, op)).
Proof.
  unfold Sail.ext_decode, Sail.encdec_backwards. cbn beta zeta.
  select_op_guard false ltac:(rewrite op_not_zicbop, !Bool.andb_false_r; reflexivity).
  reduce_return.
  rewrite skip_disabled_ntl at 1. reduce_return.
  rewrite pause_disabled at 1. rewrite and_boolM_false at 1. reduce_return.
  rewrite lp_disabled at 1. rewrite and_boolM_false at 1. reduce_return.
  select_op_guard false ltac:(rewrite (sail_low7 32), encode_op_opcode,
    reg_decoding_matches; vm_compute; reflexivity).
  reduce_return.
  do 7 (select_op_guard false ltac:(simplify_opcode; reflexivity); reduce_return).
  select_rtype_arm op ST.ADD.
  select_rtype_arm op ST.SLT.
  select_rtype_arm op ST.SLTU.
  select_rtype_arm op ST.AND.
  select_rtype_arm op ST.OR.
  select_rtype_arm op ST.XOR.
  select_rtype_arm op ST.SLL.
  select_rtype_arm op ST.SRL.
  select_rtype_arm op ST.SUB.
  assert (op = ST.SRA) as -> by (destruct op; try reflexivity; discriminate).
  select_op_guard true ltac:(solve_rtype_guard).
  finish_rtype.
Qed.

Corollary sail_decode_add rs1 rs2 rd :
  Sail.ext_decode (encode_op ST.ADD rs1 rs2 rd) =
    ST.returnM (ST.RTYPE (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, ST.ADD)).
Proof. apply sail_decode_op. Qed.

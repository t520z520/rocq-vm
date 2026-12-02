From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailWordOps Bitfield ExecEquiv_OpImm.

Open Scope Z_scope.
Local Set Printing Depth 8.

Definition iop_funct3 op : bv 3 :=
  Z_to_bv 3 (match op with
  | ST.ADDI => 0 | ST.SLTI => 2 | ST.SLTIU => 3
  | ST.XORI => 4 | ST.ORI => 6 | ST.ANDI => 7
  end).

Definition encode_opimm op (imm : bv 12) (rs rd : reg_id) : word32 :=
  bv_concat 32 imm (bv_concat 20 rs (bv_concat 15 (iop_funct3 op)
    (bv_concat 12 rd (Z_to_bv 7 0x13)))).

(* Match concrete sums as well as (n + m), without expanding concat or
   taking apart the low-level well-formedness proof in a bitvector. *)
Local Ltac low_concat n m :=
  rewrite (extract_concat_low n m) by lia.
Local Ltac high_concat n m :=
  rewrite (extract_concat_high n m); rewrite extract_all.

Lemma encode_opimm_opcode op imm rs rd :
  bv_extract 0 7 (encode_opimm op imm rs rd) = Z_to_bv 7 0x13.
Proof.
  unfold encode_opimm.
  low_concat 12%N 20%N. low_concat 5%N 15%N. low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply extract_all.
Qed.

Lemma encode_opimm_low_two op imm rs rd :
  bv_extract 0 2 (encode_opimm op imm rs rd) = Z_to_bv 2 3.
Proof.
  unfold encode_opimm.
  low_concat 12%N 20%N. low_concat 5%N 15%N. low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply bv_eq. reflexivity.
Qed.

Lemma encode_opimm_rd op imm rs rd :
  bv_extract 7 5 (encode_opimm op imm rs rd) = rd.
Proof.
  unfold encode_opimm. low_concat 12%N 20%N. low_concat 5%N 15%N. low_concat 3%N 12%N.
  high_concat 5%N 7%N. reflexivity.
Qed.

Lemma encode_opimm_funct3 op imm rs rd :
  bv_extract 12 3 (encode_opimm op imm rs rd) = iop_funct3 op.
Proof.
  unfold encode_opimm. low_concat 12%N 20%N. low_concat 5%N 15%N.
  high_concat 3%N 12%N. reflexivity.
Qed.

Lemma encode_opimm_rs op imm rs rd :
  bv_extract 15 5 (encode_opimm op imm rs rd) = rs.
Proof. unfold encode_opimm. low_concat 12%N 20%N. high_concat 5%N 15%N. reflexivity. Qed.

Lemma encode_opimm_immediate op imm rs rd :
  bv_extract 20 12 (encode_opimm op imm rs rd) = imm.
Proof. unfold encode_opimm. high_concat 12%N 20%N. reflexivity. Qed.

Theorem vm_decode_opimm op imm rs rd :
  decode32 (encode_opimm op imm rs rd) = Some (I_OpImm (vm_iop op) rd rs (sext64 imm)).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_opimm_opcode.
  change (bv_unsigned (Z_to_bv 7 0x13)) with 0x13.
  cbn iota. unfold imm_I.
  rewrite encode_opimm_funct3, encode_opimm_rd, encode_opimm_rs, encode_opimm_immediate.
  destruct op; reflexivity.
Qed.

Local Lemma reg_encoding_id (r : reg_id) :
  Sail.encdec_reg_forwards (ST.Regidx r) = r.
Proof.
  change (bv_zero_extend 5 r = r).
  apply bv_eq. now rewrite bv_zero_extend_unsigned by lia.
Qed.

Local Lemma iop_encoding op : Sail.encdec_iop_forwards op = iop_funct3 op.
Proof. destruct op; apply bv_eq; reflexivity. Qed.

Theorem sail_encode_opimm op (imm : bv 12) (rs rd : reg_id) :
  Sail.encdec_forwards (ST.ITYPE (imm, ST.Regidx rs, ST.Regidx rd, op)) =
    ST.returnM (encode_opimm op imm rs rd).
Proof.
  unfold Sail.encdec_forwards. cbn iota.
  rewrite !reg_encoding_id, iop_encoding.
  reflexivity.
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

Local Lemma iop_decoding_matches op : Sail.encdec_iop_backwards_matches (iop_funct3 op) = true.
Proof. destruct op; vm_compute; reflexivity. Qed.

Local Lemma iop_decoding_id op :
  Sail.encdec_iop_backwards (iop_funct3 op) = ST.returnM op.
Proof. destruct op; vm_compute; reflexivity. Qed.

Local Lemma low20_opimm op imm rs rd :
  bv_extract 0 20 (encode_opimm op imm rs rd) =
    bv_concat 20 rs (bv_concat 15 (iop_funct3 op) (bv_concat 12 rd (Z_to_bv 7 0x13))).
Proof. unfold encode_opimm. low_concat 12%N 20%N. apply extract_all. Qed.

Local Lemma opimm_not_ntl op imm rs rd :
  @eq_vec 20 (@subrange_vec_dec 32 (encode_opimm op imm rs rd) 19 0)
    (Z_to_bv 20 0x33) = false.
Proof.
  apply eq_vec_false_iff. rewrite (sail_low20 32), low20_opimm.
  intro He. apply (f_equal (bv_extract 0 7)) in He.
  rewrite (extract_concat_low 5 15), (extract_concat_low 3 12), (extract_concat_low 5 7)
    in He by lia.
  rewrite extract_all in He. apply (f_equal bv_unsigned) in He. discriminate He.
Qed.

Local Lemma pause_disabled : Sail.currentlyEnabled ST.Ext_Zihintpause = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Local Lemma lp_disabled : Sail.currentlyEnabled ST.Ext_Zicfilp = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Local Lemma zicbop_disabled : Sail.currentlyEnabled ST.Ext_Zicbop = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Local Lemma prefetch_decode_succeeds (code : bv 5) :
  Sail.encdec_cbop_zicbop_backwards_matches code = true ->
  exists op, Sail.encdec_cbop_zicbop_backwards code = ST.returnM op.
Proof.
  unfold Sail.encdec_cbop_zicbop_backwards_matches, Sail.encdec_cbop_zicbop_backwards.
  cbn zeta. intros Hmatch.
  repeat match type of Hmatch with
  | context [if ?c then _ else _] => destruct c
  end; try discriminate Hmatch; eexists; reflexivity.
Qed.

(* ORI with rd=x0 can match the prefetch guard. A matching cbop code
   decodes successfully; the disabled extension then yields None. *)
Local Lemma skip_disabled_prefetch (code rs : bv 5) matches
    (build : ST.cbop_zicbop -> ST.regidx -> ST.instruction) :
  (if ((Sail.encdec_cbop_zicbop_backwards_matches code &&
       Sail.encdec_reg_backwards_matches rs) && matches)%bool then
    ST.Defs.bind (Sail.encdec_cbop_zicbop_backwards code) (fun op =>
      ST.Defs.bind (Sail.encdec_reg_backwards rs) (fun r =>
        ST.Defs.bind (Sail.currentlyEnabled ST.Ext_Zicbop) (fun enabled =>
          ST.returnM (if enabled then Some (build op r) else None))))
   else ST.returnM None) = ST.returnM None.
Proof.
  rewrite reg_decoding_matches, reg_decoding_id, zicbop_disabled.
  destruct (Sail.encdec_cbop_zicbop_backwards_matches code) eqn:H; [|reflexivity].
  destruct matches; [|reflexivity].
  destruct (prefetch_decode_succeeds code H) as [op ->]. reflexivity.
Qed.

Local Lemma bind_return {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.

Local Lemma and_boolM_false (m : ST.M bool) :
  ST.Defs.and_boolM (ST.returnM false) m = ST.returnM false.
Proof. reflexivity. Qed.

Local Ltac reduce_return := rewrite bind_return at 1; cbn beta iota zeta.

(* Prove an equality for just the first guard and substitute that equality
   once, before the remainder of the decoder is inspected. *)
Local Ltac select_decoder_guard flag solve_guard :=
  lazymatch goal with
  | |- ?bind (if ?test then _ else _) _ = _ =>
    let Htest := fresh in
    assert (Htest : test = flag) by solve_guard;
    rewrite Htest at 1; clear Htest; cbn beta iota zeta
  end.

Local Ltac simplify_opcode :=
  rewrite (sail_low7 32), encode_opimm_opcode;
  match goal with
  | |- context [@eq_vec ?width ?opcode ?literal] =>
    let n := eval compute in width in constr_eq n 7%Z;
    let flag := eval vm_compute in (@eq_vec width opcode literal) in
    let H := fresh in
    assert (H : @eq_vec width opcode literal = flag) by (vm_compute; reflexivity);
    rewrite H; try rewrite !Bool.andb_false_r
  end.

Theorem sail_decode_opimm op (imm : bv 12) (rs rd : reg_id) :
  Sail.ext_decode (encode_opimm op imm rs rd) =
    ST.returnM (ST.ITYPE (imm, ST.Regidx rs, ST.Regidx rd, op)).
Proof.
  unfold Sail.ext_decode, Sail.encdec_backwards.
  cbn beta zeta.
  rewrite skip_disabled_prefetch at 1.
  reduce_return.
  select_decoder_guard false ltac:(rewrite opimm_not_ntl, !Bool.andb_false_r; reflexivity).
  reduce_return.
  rewrite pause_disabled at 1. rewrite and_boolM_false at 1. reduce_return.
  rewrite lp_disabled at 1. rewrite and_boolM_false at 1. reduce_return.
  select_decoder_guard false ltac:(rewrite (sail_low7 32), encode_opimm_opcode,
    reg_decoding_matches; vm_compute; reflexivity).
  reduce_return.
  do 3 (select_decoder_guard false ltac:(simplify_opcode; reflexivity); reduce_return).
  select_decoder_guard true ltac:(simplify_opcode;
    rewrite !reg_decoding_matches, sail_slice_funct3, encode_opimm_funct3,
      iop_decoding_matches; reflexivity).
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = _ =>
    let H := fresh in
    assert (H : body = ST.returnM (Some (ST.ITYPE (imm, ST.Regidx rs, ST.Regidx rd, op)))) by
      (rewrite sail_slice_rs1, sail_slice_rd, sail_slice_funct3, sail_slice_imm12,
        encode_opimm_rs, encode_opimm_rd, encode_opimm_funct3, encode_opimm_immediate,
        !reg_decoding_id, iop_decoding_id; reflexivity);
    rewrite H at 1; reflexivity
  end.
Qed.

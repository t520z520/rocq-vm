From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailWordOps Bitfield ExecEquiv_ShiftImm.

Open Scope Z_scope.
Local Set Printing Depth 8.

Definition sop_funct3 (op : ST.sop) : bv 3 :=
  Z_to_bv 3 (match op with ST.SLLI => 1 | ST.SRLI | ST.SRAI => 5 end).

Definition sop_funct6 (op : ST.sop) : bv 6 :=
  Z_to_bv 6 (match op with ST.SLLI | ST.SRLI => 0 | ST.SRAI => 0x10 end).

Definition encode_shiftimm (op : ST.sop) (shamt : bv 6) (rs rd : reg_id) : word32 :=
  bv_concat 32 (sop_funct6 op)
    (bv_concat 26 shamt (bv_concat 20 rs (bv_concat 15 (sop_funct3 op)
      (bv_concat 12 rd (Z_to_bv 7 0x13))))).

Definition sopw_funct3 (op : ST.sopw) : bv 3 :=
  Z_to_bv 3 (match op with ST.SLLIW => 1 | ST.SRLIW | ST.SRAIW => 5 end).

Definition sopw_funct7 (op : ST.sopw) : bv 7 :=
  Z_to_bv 7 (match op with ST.SLLIW | ST.SRLIW => 0 | ST.SRAIW => 0x20 end).

Definition encode_shiftimm32 (op : ST.sopw) (shamt : bv 5) (rs rd : reg_id) : word32 :=
  bv_concat 32 (sopw_funct7 op)
    (bv_concat 25 shamt (bv_concat 20 rs (bv_concat 15 (sopw_funct3 op)
      (bv_concat 12 rd (Z_to_bv 7 0x1B))))).

Definition encode_addiw (imm : bv 12) (rs rd : reg_id) : word32 :=
  bv_concat 32 imm
    (bv_concat 20 rs (bv_concat 15 (Z_to_bv 3 0)
      (bv_concat 12 rd (Z_to_bv 7 0x1B)))).

Local Ltac low_concat n m := rewrite (extract_concat_low n m) by lia.
Local Ltac high_concat n m := rewrite (extract_concat_high n m); apply extract_all.

(* Field extraction lemmas for encode_shiftimm *)

Lemma encode_shiftimm_opcode op shamt rs rd :
  bv_extract 0 7 (encode_shiftimm op shamt rs rd) = Z_to_bv 7 0x13.
Proof.
  unfold encode_shiftimm.
  low_concat 6%N 26%N. low_concat 6%N 20%N. low_concat 5%N 15%N.
  low_concat 3%N 12%N. low_concat 5%N 7%N. apply extract_all.
Qed.

Lemma encode_shiftimm_rd op shamt rs rd :
  bv_extract 7 5 (encode_shiftimm op shamt rs rd) = rd.
Proof.
  unfold encode_shiftimm.
  low_concat 6%N 26%N. low_concat 6%N 20%N. low_concat 5%N 15%N.
  low_concat 3%N 12%N. high_concat 5%N 7%N.
Qed.

Lemma encode_shiftimm_funct3 op shamt rs rd :
  bv_extract 12 3 (encode_shiftimm op shamt rs rd) = sop_funct3 op.
Proof.
  unfold encode_shiftimm.
  low_concat 6%N 26%N. low_concat 6%N 20%N. low_concat 5%N 15%N.
  high_concat 3%N 12%N.
Qed.

Lemma encode_shiftimm_rs op shamt rs rd :
  bv_extract 15 5 (encode_shiftimm op shamt rs rd) = rs.
Proof.
  unfold encode_shiftimm.
  low_concat 6%N 26%N. low_concat 6%N 20%N. high_concat 5%N 15%N.
Qed.

Lemma encode_shiftimm_shamt op shamt rs rd :
  bv_extract 20 6 (encode_shiftimm op shamt rs rd) = shamt.
Proof.
  unfold encode_shiftimm. low_concat 6%N 26%N. high_concat 6%N 20%N.
Qed.

Lemma encode_shiftimm_funct6 op shamt rs rd :
  bv_extract 26 6 (encode_shiftimm op shamt rs rd) = sop_funct6 op.
Proof.
  unfold encode_shiftimm. high_concat 6%N 26%N.
Qed.

(* Field extraction lemmas for encode_shiftimm32 *)

Lemma encode_shiftimm32_opcode op shamt rs rd :
  bv_extract 0 7 (encode_shiftimm32 op shamt rs rd) = Z_to_bv 7 0x1B.
Proof.
  unfold encode_shiftimm32.
  low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N.
  low_concat 3%N 12%N. low_concat 5%N 7%N. apply extract_all.
Qed.

Lemma encode_shiftimm32_rd op shamt rs rd :
  bv_extract 7 5 (encode_shiftimm32 op shamt rs rd) = rd.
Proof.
  unfold encode_shiftimm32.
  low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N.
  low_concat 3%N 12%N. high_concat 5%N 7%N.
Qed.

Lemma encode_shiftimm32_funct3 op shamt rs rd :
  bv_extract 12 3 (encode_shiftimm32 op shamt rs rd) = sopw_funct3 op.
Proof.
  unfold encode_shiftimm32.
  low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N.
  high_concat 3%N 12%N.
Qed.

Lemma encode_shiftimm32_rs op shamt rs rd :
  bv_extract 15 5 (encode_shiftimm32 op shamt rs rd) = rs.
Proof.
  unfold encode_shiftimm32.
  low_concat 7%N 25%N. low_concat 5%N 20%N. high_concat 5%N 15%N.
Qed.

Lemma encode_shiftimm32_shamt op shamt rs rd :
  bv_extract 20 5 (encode_shiftimm32 op shamt rs rd) = shamt.
Proof.
  unfold encode_shiftimm32. low_concat 7%N 25%N. high_concat 5%N 20%N.
Qed.

Lemma encode_shiftimm32_funct7 op shamt rs rd :
  bv_extract 25 7 (encode_shiftimm32 op shamt rs rd) = sopw_funct7 op.
Proof.
  unfold encode_shiftimm32. high_concat 7%N 25%N.
Qed.

(* Field extraction lemmas for encode_addiw *)

Lemma encode_addiw_opcode imm rs rd :
  bv_extract 0 7 (encode_addiw imm rs rd) = Z_to_bv 7 0x1B.
Proof.
  unfold encode_addiw.
  low_concat 12%N 20%N. low_concat 5%N 15%N. low_concat 3%N 12%N.
  low_concat 5%N 7%N. apply extract_all.
Qed.

Lemma encode_addiw_rd imm rs rd :
  bv_extract 7 5 (encode_addiw imm rs rd) = rd.
Proof.
  unfold encode_addiw.
  low_concat 12%N 20%N. low_concat 5%N 15%N. low_concat 3%N 12%N.
  high_concat 5%N 7%N.
Qed.

Lemma encode_addiw_funct3 imm rs rd :
  bv_extract 12 3 (encode_addiw imm rs rd) = Z_to_bv 3 0.
Proof.
  unfold encode_addiw.
  low_concat 12%N 20%N. low_concat 5%N 15%N. high_concat 3%N 12%N.
Qed.

Lemma encode_addiw_rs imm rs rd :
  bv_extract 15 5 (encode_addiw imm rs rd) = rs.
Proof.
  unfold encode_addiw.
  low_concat 12%N 20%N. high_concat 5%N 15%N.
Qed.

Lemma encode_addiw_immediate imm rs rd :
  bv_extract 20 12 (encode_addiw imm rs rd) = imm.
Proof.
  unfold encode_addiw. high_concat 12%N 20%N.
Qed.

(* RocqVM decode32 theorems *)

Theorem vm_decode_shiftimm op shamt rs rd :
  decode32 (encode_shiftimm op shamt rs rd) = Some (I_OpImm (vm_sop op) rd rs (zext64 shamt)).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_shiftimm_opcode.
  change (bv_unsigned (Z_to_bv 7 0x13)) with 0x13.
  cbn iota.
  rewrite encode_shiftimm_funct3, encode_shiftimm_funct6,
    encode_shiftimm_rd, encode_shiftimm_rs, encode_shiftimm_shamt.
  destruct op; reflexivity.
Qed.

Theorem vm_decode_shiftimm32 op shamt rs rd :
  decode32 (encode_shiftimm32 op shamt rs rd) = Some (I_OpImm32 (vm_sopw op) rd rs (zext64 shamt)).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_shiftimm32_opcode.
  change (bv_unsigned (Z_to_bv 7 0x1B)) with 0x1B.
  cbn iota.
  rewrite encode_shiftimm32_funct3, encode_shiftimm32_funct7,
    encode_shiftimm32_rd, encode_shiftimm32_rs, encode_shiftimm32_shamt.
  destruct op; reflexivity.
Qed.

Theorem vm_decode_addiw imm rs rd :
  decode32 (encode_addiw imm rs rd) = Some (I_OpImm32 Alu32ADD rd rs (sext64 imm)).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_addiw_opcode.
  change (bv_unsigned (Z_to_bv 7 0x1B)) with 0x1B.
  cbn iota. unfold imm_I.
  rewrite encode_addiw_funct3, encode_addiw_rd, encode_addiw_rs, encode_addiw_immediate.
  reflexivity.
Qed.

(* Sail forward encoding theorems *)

Local Lemma reg_encoding_id (r : reg_id) :
  Sail.encdec_reg_forwards (ST.Regidx r) = r.
Proof.
  change (bv_zero_extend 5 r = r).
  apply bv_eq. now rewrite bv_zero_extend_unsigned by lia.
Qed.

Theorem sail_encode_shiftimm op (shamt : bv 6) (rs rd : reg_id) :
  Sail.encdec_forwards (ST.SHIFTIOP (shamt, ST.Regidx rs, ST.Regidx rd, op)) =
    ST.returnM (encode_shiftimm op shamt rs rd).
Proof.
  destruct op; unfold Sail.encdec_forwards; cbn iota;
    rewrite !reg_encoding_id; reflexivity.
Qed.

Theorem sail_encode_shiftimm32 op (shamt : bv 5) (rs rd : reg_id) :
  Sail.encdec_forwards (ST.SHIFTIWOP (shamt, ST.Regidx rs, ST.Regidx rd, op)) =
    ST.returnM (encode_shiftimm32 op shamt rs rd).
Proof.
  destruct op; unfold Sail.encdec_forwards; cbn iota;
    rewrite !reg_encoding_id; reflexivity.
Qed.

Theorem sail_encode_addiw (imm : bv 12) (rs rd : reg_id) :
  Sail.encdec_forwards (ST.ADDIW (imm, ST.Regidx rs, ST.Regidx rd)) =
    ST.returnM (encode_addiw imm rs rd).
Proof.
  unfold Sail.encdec_forwards. cbn iota.
  rewrite !reg_encoding_id. reflexivity.
Qed.

(* Sail backwards decoding helpers *)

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

Local Lemma not_ntl_by_opcode (w : mword 32) :
  bv_extract 0 7 w <> Z_to_bv 7 0x33 ->
  @eq_vec 20 (@subrange_vec_dec 32 w 19 0) (Z_to_bv 20 0x33) = false.
Proof.
  intros Hne. apply eq_vec_false_iff. rewrite (sail_low20 32).
  intro He. apply (f_equal bv_unsigned) in He.
  rewrite bv_extract_0_unsigned in He.
  apply (f_equal (fun x => x mod 2 ^ 7)) in He.
  unfold bv_wrap, bv_modulus in He.
  rewrite <- Znumtheory.Zmod_div_mod in He by (try lia; exists (2 ^ 13); reflexivity).
  apply Hne. apply bv_eq. rewrite bv_extract_0_unsigned. exact He.
Qed.

Local Lemma bind_return {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.

Local Lemma and_boolM_false (m : ST.M bool) :
  ST.Defs.and_boolM (ST.returnM false) m = ST.returnM false.
Proof. reflexivity. Qed.

Local Ltac reduce_return := rewrite bind_return at 1; cbn beta iota zeta.

Local Ltac select_decoder_guard flag solve_guard :=
  lazymatch goal with
  | |- ?bind (if ?test then _ else _) _ = _ =>
    let Htest := fresh in
    assert (Htest : test = flag) by solve_guard;
    rewrite Htest at 1; clear Htest; cbn beta iota zeta
  end.

Local Ltac simplify_opcode_with op_lemma :=
  rewrite (sail_low7 32), op_lemma;
  lazymatch goal with
  | |- context [@eq_vec ?width (Z_to_bv 7 ?v) ?literal] =>
    let flag := eval vm_compute in (@eq_vec width (Z_to_bv 7 v) literal) in
    let H := fresh in
    assert (H : @eq_vec width (Z_to_bv 7 v) literal = flag) by (vm_compute; reflexivity);
    rewrite H; try rewrite !Bool.andb_false_r
  end.

Local Lemma sail_slice_funct6 (x : mword 32) :
  subrange_vec_dec x 31 26 = bv_extract 26 6 x.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx. rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Local Lemma sail_slice_shamt6 (x : mword 32) :
  subrange_vec_dec x 25 20 = bv_extract 20 6 x.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx. rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Local Ltac solve_shiftimm_guard :=
  rewrite (sail_low7 32), encode_shiftimm_opcode,
    sail_slice_funct6, sail_slice_funct3,
    encode_shiftimm_funct6, encode_shiftimm_funct3,
    !reg_decoding_matches; vm_compute; reflexivity.

Local Ltac finish_shiftimm :=
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = ST.returnM ?ins =>
    let H := fresh in
    assert (H : body = ST.returnM (Some ins)) by
      (rewrite sail_slice_rs1, sail_slice_rd, sail_slice_shamt6,
         encode_shiftimm_rs, encode_shiftimm_rd, encode_shiftimm_shamt,
         !reg_decoding_id;
       change (Sail.xlen =? 64) with true; cbn [orb]; reflexivity);
    rewrite H at 1; reflexivity
  end.

Theorem sail_decode_shiftimm op (shamt : bv 6) (rs rd : reg_id) :
  Sail.ext_decode (encode_shiftimm op shamt rs rd) =
    ST.returnM (ST.SHIFTIOP (shamt, ST.Regidx rs, ST.Regidx rd, op)).
Proof.
  unfold Sail.ext_decode, Sail.encdec_backwards.
  cbn beta zeta.
  rewrite skip_disabled_prefetch at 1.
  reduce_return.
  select_decoder_guard false ltac:(
    rewrite not_ntl_by_opcode by (rewrite encode_shiftimm_opcode; intro H; apply (f_equal bv_unsigned) in H; discriminate H);
    rewrite !Bool.andb_false_r; reflexivity).
  reduce_return.
  rewrite pause_disabled at 1. rewrite and_boolM_false at 1. reduce_return.
  rewrite lp_disabled at 1. rewrite and_boolM_false at 1. reduce_return.
  select_decoder_guard false ltac:(rewrite (sail_low7 32), encode_shiftimm_opcode,
    reg_decoding_matches; vm_compute; reflexivity).
  reduce_return.
  do 3 (select_decoder_guard false ltac:(simplify_opcode_with encode_shiftimm_opcode; reflexivity); reduce_return).
  select_decoder_guard false ltac:(
    simplify_opcode_with encode_shiftimm_opcode;
    rewrite sail_slice_funct3, encode_shiftimm_funct3;
    destruct op; vm_compute; reflexivity).
  reduce_return.
  (* SLLI *)
  select_decoder_guard (match op with ST.SLLI => true | _ => false end)
    ltac:(destruct op; solve_shiftimm_guard).
  destruct op.
  - cbn beta iota zeta. finish_shiftimm.
  - cbn beta iota zeta. reduce_return.
    (* SRLI *)
    select_decoder_guard true ltac:(solve_shiftimm_guard).
    finish_shiftimm.
  - cbn beta iota zeta. reduce_return.
    (* SRLI false, then SRAI true *)
    select_decoder_guard false ltac:(solve_shiftimm_guard).
    reduce_return.
    select_decoder_guard true ltac:(solve_shiftimm_guard).
    finish_shiftimm.
Qed.

Local Lemma bind_option_none {A} (next : ST.M A) :
  ST.Defs.bind (ST.returnM None)
    (fun w => match w with Some x => ST.returnM x | None => next end) = next.
Proof. reflexivity. Qed.

Local Lemma bind_if_false_none {A} (t : ST.M (option A)) (next : ST.M A) :
  ST.Defs.bind (if false then t else ST.returnM None)
    (fun w => match w with Some x => ST.returnM x | None => next end) = next.
Proof. reflexivity. Qed.

Local Ltac skip_decoder_arm solve_guard :=
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then _ else _) _ = _ =>
    let Htest := fresh in
    assert (Htest : test = false) by solve_guard;
    rewrite Htest at 1; clear Htest;
    rewrite bind_if_false_none at 1
  end.

Local Ltac skip_opcode op_lemma :=
  skip_decoder_arm ltac:(simplify_opcode_with op_lemma; reflexivity).

Theorem sail_decode_addiw (imm : bv 12) (rs rd : reg_id) :
  Sail.ext_decode (encode_addiw imm rs rd) =
    ST.returnM (ST.ADDIW (imm, ST.Regidx rs, ST.Regidx rd)).
Proof.
  unfold Sail.ext_decode, Sail.encdec_backwards.
  cbn beta zeta.
  rewrite skip_disabled_prefetch at 1.
  reduce_return.
  select_decoder_guard false ltac:(
    rewrite not_ntl_by_opcode by (rewrite encode_addiw_opcode; intro H; apply (f_equal bv_unsigned) in H; discriminate H);
    rewrite !Bool.andb_false_r; reflexivity).
  reduce_return.
  rewrite pause_disabled at 1. rewrite and_boolM_false at 1. reduce_return.
  rewrite lp_disabled at 1. rewrite and_boolM_false at 1. reduce_return.
  select_decoder_guard false ltac:(rewrite (sail_low7 32), encode_addiw_opcode,
    reg_decoding_matches; vm_compute; reflexivity).
  reduce_return.
  repeat (select_decoder_guard false ltac:(simplify_opcode_with encode_addiw_opcode; reflexivity); reduce_return).
  select_decoder_guard true ltac:(
    simplify_opcode_with encode_addiw_opcode;
    rewrite sail_slice_funct3, encode_addiw_funct3, !reg_decoding_matches;
    vm_compute; reflexivity).
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = ST.returnM ?ins =>
    let H := fresh in
    assert (H : body = ST.returnM (Some ins)) by
      (rewrite sail_slice_rs1, sail_slice_rd, sail_slice_imm12,
         encode_addiw_rs, encode_addiw_rd, encode_addiw_immediate,
         !reg_decoding_id;
       change (Sail.xlen =? 64) with true; cbn iota; reflexivity);
    rewrite H at 1; reflexivity
  end.
Qed.

Local Ltac solve_shiftimm32_guard :=
  rewrite (sail_low7 32), encode_shiftimm32_opcode,
    sail_slice_funct7, sail_slice_funct3,
    encode_shiftimm32_funct7, encode_shiftimm32_funct3,
    !reg_decoding_matches; vm_compute; reflexivity.

Local Ltac finish_shiftimm32 :=
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = ST.returnM ?ins =>
    let H := fresh in
    assert (H : body = ST.returnM (Some ins)) by
      (rewrite sail_slice_rs1, sail_slice_rd, sail_slice_rs2,
         encode_shiftimm32_rs, encode_shiftimm32_rd, encode_shiftimm32_shamt,
         !reg_decoding_id;
       change (Sail.xlen =? 64) with true; cbn iota; reflexivity);
    rewrite H at 1; reflexivity
  end.

Theorem sail_decode_shiftimm32 op (shamt : bv 5) (rs rd : reg_id) :
  Sail.ext_decode (encode_shiftimm32 op shamt rs rd) =
    ST.returnM (ST.SHIFTIWOP (shamt, ST.Regidx rs, ST.Regidx rd, op)).
Proof.
  unfold Sail.ext_decode, Sail.encdec_backwards.
  cbn beta zeta.
  rewrite skip_disabled_prefetch at 1.
  reduce_return.
  select_decoder_guard false ltac:(
    rewrite not_ntl_by_opcode by (rewrite encode_shiftimm32_opcode; intro H; apply (f_equal bv_unsigned) in H; discriminate H);
    rewrite !Bool.andb_false_r; reflexivity).
  reduce_return.
  rewrite pause_disabled at 1. rewrite and_boolM_false at 1. reduce_return.
  rewrite lp_disabled at 1. rewrite and_boolM_false at 1. reduce_return.
  select_decoder_guard false ltac:(rewrite (sail_low7 32), encode_shiftimm32_opcode,
    reg_decoding_matches; vm_compute; reflexivity).
  reduce_return.
  repeat (select_decoder_guard false ltac:(simplify_opcode_with encode_shiftimm32_opcode; reflexivity); reduce_return).
  (* ADDIW: opcode matches 0x1B, funct3 is 1 or 5 != 0 *)
  select_decoder_guard false ltac:(
    simplify_opcode_with encode_shiftimm32_opcode;
    rewrite sail_slice_funct3, encode_shiftimm32_funct3;
    destruct op; vm_compute; reflexivity).
  reduce_return.
  (* RTYPEW: ADDW, SUBW, SLLW, SRLW, SRAW (opcode 0x3B) *)
  repeat (select_decoder_guard false ltac:(simplify_opcode_with encode_shiftimm32_opcode; reflexivity); reduce_return).
  (* SLLIW *)
  select_decoder_guard (match op with ST.SLLIW => true | _ => false end)
    ltac:(destruct op; solve_shiftimm32_guard).
  destruct op.
  - cbn beta iota zeta. finish_shiftimm32.
  - cbn beta iota zeta. reduce_return.
    (* SRLIW *)
    select_decoder_guard true ltac:(solve_shiftimm32_guard).
    finish_shiftimm32.
  - cbn beta iota zeta. reduce_return.
    (* SRLIW false, then SRAIW true *)
    select_decoder_guard false ltac:(solve_shiftimm32_guard).
    reduce_return.
    select_decoder_guard true ltac:(solve_shiftimm32_guard).
    finish_shiftimm32.
Qed.

From Stdlib Require Import ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailWordOps Bitfield ExecEquiv_Branch.

Open Scope Z_scope.

Definition bop_funct3 (op : ST.bop) : bv 3 :=
  Z_to_bv 3 (match op with
  | ST.BEQ => 0 | ST.BNE => 1 | ST.BLT => 4
  | ST.BGE => 5 | ST.BLTU => 6 | ST.BGEU => 7
  end).

Definition encode_branch (op : ST.bop) (imm12 : bv 12) (rs1 rs2 : reg_id) : word32 :=
  bv_concat 32 (bv_extract 11 1 imm12)
    (bv_concat 31 (bv_extract 4 6 imm12)
      (bv_concat 25 rs2
        (bv_concat 20 rs1
          (bv_concat 15 (bop_funct3 op)
            (bv_concat 12 (bv_extract 0 4 imm12)
              (bv_concat 8 (bv_extract 10 1 imm12) (Z_to_bv 7 0x63))))))).

Local Ltac low_concat n m := rewrite (extract_concat_low n m) by lia.
Local Ltac high_concat n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma encode_branch_opcode op imm12 rs1 rs2 :
  bv_extract 0 7 (encode_branch op imm12 rs1 rs2) = Z_to_bv 7 0x63.
Proof.
  unfold encode_branch.
  low_concat 1%N 31%N. low_concat 6%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. low_concat 3%N 12%N. low_concat 4%N 8%N.
  low_concat 1%N 7%N. apply extract_all.
Qed.

Lemma encode_branch_b11 op imm12 rs1 rs2 :
  bv_extract 7 1 (encode_branch op imm12 rs1 rs2) = bv_extract 10 1 imm12.
Proof.
  unfold encode_branch.
  low_concat 1%N 31%N. low_concat 6%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. low_concat 3%N 12%N. low_concat 4%N 8%N.
  high_concat 1%N 7%N.
Qed.

Lemma encode_branch_b4_1 op imm12 rs1 rs2 :
  bv_extract 8 4 (encode_branch op imm12 rs1 rs2) = bv_extract 0 4 imm12.
Proof.
  unfold encode_branch.
  low_concat 1%N 31%N. low_concat 6%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. low_concat 3%N 12%N. high_concat 4%N 8%N.
Qed.

Lemma encode_branch_funct3 op imm12 rs1 rs2 :
  bv_extract 12 3 (encode_branch op imm12 rs1 rs2) = bop_funct3 op.
Proof.
  unfold encode_branch.
  low_concat 1%N 31%N. low_concat 6%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. high_concat 3%N 12%N.
Qed.

Lemma encode_branch_rs1 op imm12 rs1 rs2 :
  bv_extract 15 5 (encode_branch op imm12 rs1 rs2) = rs1.
Proof.
  unfold encode_branch.
  low_concat 1%N 31%N. low_concat 6%N 25%N. low_concat 5%N 20%N.
  high_concat 5%N 15%N.
Qed.

Lemma encode_branch_rs2 op imm12 rs1 rs2 :
  bv_extract 20 5 (encode_branch op imm12 rs1 rs2) = rs2.
Proof.
  unfold encode_branch.
  low_concat 1%N 31%N. low_concat 6%N 25%N. high_concat 5%N 20%N.
Qed.

Lemma encode_branch_b10_5 op imm12 rs1 rs2 :
  bv_extract 25 6 (encode_branch op imm12 rs1 rs2) = bv_extract 4 6 imm12.
Proof.
  unfold encode_branch.
  low_concat 1%N 31%N. high_concat 6%N 25%N.
Qed.

Lemma encode_branch_b12 op imm12 rs1 rs2 :
  bv_extract 31 1 (encode_branch op imm12 rs1 rs2) = bv_extract 11 1 imm12.
Proof.
  unfold encode_branch.
  high_concat 1%N 31%N.
Qed.

Local Lemma concat_extract_split n m (x : bv (n + m)) :
  bv_concat (n + m) (bv_extract m n x) (bv_extract 0 m x) = x.
Proof.
  apply bv_eq. rewrite concat_unsigned_add, bv_extract_unsigned, bv_extract_0_unsigned.
  rewrite Z.shiftr_div_pow2 by lia.
  unfold bv_wrap, bv_modulus.
  assert (Hx : 0 <= bv_unsigned x < 2 ^ Z.of_N (n + m)) by apply bv_unsigned_in_range.
  rewrite N2Z.inj_add, Z.pow_add_r in Hx by lia.
  rewrite Z.mod_small with (a := bv_unsigned x / 2 ^ Z.of_N m) (b := 2 ^ Z.of_N n).
  - rewrite Z.mul_comm, <- Z.div_mod by (apply Z.pow_nonzero; lia). reflexivity.
  - split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.

Local Lemma extract_low_extract n s w k (x : bv n) :
  (s + w <= k)%N ->
  bv_extract s w (bv_extract 0 k x) = bv_extract s w x.
Proof.
  intro Hsw. apply bv_eq, Z.bits_inj. intro i.
  destruct (Z_lt_ge_dec i 0) as [Hneg|Hnonneg].
  - now rewrite !Z.testbit_neg_r.
  - rewrite !bv_extract_unsigned. unfold bv_wrap, bv_modulus.
    destruct (Z_lt_ge_dec i (Z.of_N w)) as [Hi|Hi].
    + rewrite !Z.mod_pow2_bits_low by lia.
      rewrite !Z.shiftr_spec by lia.
      rewrite Z.mod_pow2_bits_low by lia.
      reflexivity.
    + rewrite !Z.mod_pow2_bits_high by lia.
      reflexivity.
Qed.

Local Lemma reconstruct_imm12 (imm12 : bv 12) :
  bv_concat 12 (bv_extract 11 1 imm12)
    (bv_concat 11 (bv_extract 10 1 imm12)
      (bv_concat 10 (bv_extract 4 6 imm12) (bv_extract 0 4 imm12))) = imm12.
Proof.
  replace (bv_extract 4 6 imm12) with (bv_extract 4 6 (bv_extract 0 10 imm12))
    by (apply extract_low_extract; lia).
  replace (bv_extract 0 4 imm12) with (bv_extract 0 4 (bv_extract 0 10 imm12))
    by (apply extract_low_extract; lia).
  pose proof (concat_extract_split 6%N 4%N (bv_extract 0 10 imm12)) as H1.
  change (6 + 4)%N with 10%N in H1. rewrite H1.
  replace (bv_extract 10 1 imm12) with (bv_extract 10 1 (bv_extract 0 11 imm12))
    by (apply extract_low_extract; lia).
  replace (bv_extract 0 10 imm12) with (bv_extract 0 10 (bv_extract 0 11 imm12))
    by (apply extract_low_extract; lia).
  pose proof (concat_extract_split 1%N 10%N (bv_extract 0 11 imm12)) as H2.
  change (1 + 10)%N with 11%N in H2. rewrite H2.
  exact (concat_extract_split 1%N 11%N imm12).
Qed.

Local Lemma reconstruct_imm13 (imm12 : bv 12) :
  bv_concat 13 (bv_extract 11 1 imm12)
    (bv_concat 12 (bv_extract 10 1 imm12)
      (bv_concat 11 (bv_extract 4 6 imm12)
        (bv_concat 5 (bv_extract 0 4 imm12) (Z_to_bv 1 0)))) =
    bv_concat 13 imm12 (Z_to_bv 1 0).
Proof.
  apply bv_eq. rewrite <- (reconstruct_imm12 imm12) at 5.
  repeat (rewrite bv_concat_unsigned at 1; [rewrite lor_shift_add | reflexivity]).
  change (2 ^ Z.of_N 1) with 2.
  change (2 ^ Z.of_N 5) with 32. change (2 ^ Z.of_N 11) with 2048.
  change (2 ^ Z.of_N 12) with 4096. change (2 ^ Z.of_N 4) with 16.
  change (2 ^ Z.of_N 10) with 1024. ring.
Qed.

Local Lemma reconstruct_imm13_left (imm12 : bv 12) (z : bv 1) :
  bv_unsigned z = 0 ->
  bv_concat 13 (bv_concat 12 (bv_concat 8 (bv_concat 2
    (bv_extract 11 1 imm12) (bv_extract 10 1 imm12))
    (bv_extract 4 6 imm12))
    (bv_extract 0 4 imm12)) z =
  bv_concat 13 imm12 (Z_to_bv 1 0).
Proof.
  intro Hz. apply bv_eq. rewrite <- (reconstruct_imm12 imm12) at 5.
  repeat (rewrite bv_concat_unsigned at 1; [rewrite lor_shift_add | reflexivity]).
  rewrite Hz. change (bv_unsigned (Z_to_bv 1 0)) with 0.
  change (2 ^ Z.of_N 1) with 2. change (2 ^ Z.of_N 4) with 16.
  change (2 ^ Z.of_N 6) with 64. change (2 ^ Z.of_N 10) with 1024.
  change (2 ^ Z.of_N 11) with 2048. ring.
Qed.

Theorem vm_decode_branch op (imm12 : bv 12) (rs1 rs2 : reg_id) :
  decode32 (encode_branch op imm12 rs1 rs2) =
    Some (I_Branch (vm_bop op) rs1 rs2 (sext64 (bv_concat 13 imm12 (Z_to_bv 1 0)))).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_branch_opcode.
  change (bv_unsigned (Z_to_bv 7 0x63)) with 0x63.
  cbn iota. unfold imm_B.
  rewrite encode_branch_funct3, encode_branch_rs1, encode_branch_rs2,
    encode_branch_b12, encode_branch_b10_5, encode_branch_b4_1, encode_branch_b11,
    reconstruct_imm13.
  destruct op; reflexivity.
Qed.

Local Ltac solve_slice :=
  unfold subrange_vec_dec;
  rewrite autocast_refl;
  unfold to_word_idx;
  rewrite MachineWord.cast_idx_refl;
  reflexivity.

Local Lemma slice_imm13_0 (x : mword 13) :
  subrange_vec_dec x 0 0 = bv_extract 0 1 x.
Proof. solve_slice. Qed.

Local Lemma slice_imm13_12_1 (x : mword 13) :
  subrange_vec_dec x 12 1 = bv_extract 1 12 x.
Proof. solve_slice. Qed.

Local Lemma slice_imm12_11 (x : mword 12) : subrange_vec_dec x 11 11 = bv_extract 11 1 x.
Proof. solve_slice. Qed.

Local Lemma slice_imm12_9_4 (x : mword 12) : subrange_vec_dec x 9 4 = bv_extract 4 6 x.
Proof. solve_slice. Qed.

Local Lemma slice_imm12_3_0 (x : mword 12) : subrange_vec_dec x 3 0 = bv_extract 0 4 x.
Proof. solve_slice. Qed.

Local Lemma slice_imm12_10 (x : mword 12) : subrange_vec_dec x 10 10 = bv_extract 10 1 x.
Proof. solve_slice. Qed.

Local Lemma slice_w32_31 (x : mword 32) : subrange_vec_dec x 31 31 = bv_extract 31 1 x.
Proof. solve_slice. Qed.

Local Lemma slice_w32_30_25 (x : mword 32) : subrange_vec_dec x 30 25 = bv_extract 25 6 x.
Proof. solve_slice. Qed.

Local Lemma slice_w32_11_8 (x : mword 32) : subrange_vec_dec x 11 8 = bv_extract 8 4 x.
Proof. solve_slice. Qed.

Local Lemma slice_w32_7 (x : mword 32) : subrange_vec_dec x 7 7 = bv_extract 7 1 x.
Proof. solve_slice. Qed.

Local Lemma reg_encoding_id (r : reg_id) :
  Sail.encdec_reg_forwards (ST.Regidx r) = r.
Proof.
  change (bv_zero_extend 5 r = r).
  apply bv_eq. now rewrite bv_zero_extend_unsigned by lia.
Qed.

Local Lemma bop_encoding op : Sail.encdec_bop_forwards op = bop_funct3 op.
Proof. destruct op; apply bv_eq; reflexivity. Qed.

Theorem sail_encode_branch op (imm12 : bv 12) (rs1 rs2 : reg_id) :
  Sail.encdec_forwards
    (ST.BTYPE (bv_concat 13 imm12 (Z_to_bv 1 0), ST.Regidx rs2, ST.Regidx rs1, op)) =
    ST.returnM (encode_branch op imm12 rs1 rs2).
Proof.
  unfold Sail.encdec_forwards. cbn iota.
  rewrite slice_imm13_0, (extract_concat_low 12 1) by lia.
  rewrite extract_all.
  match goal with
  | |- context [if ?c then _ else _] =>
    replace c with true by (vm_compute; reflexivity)
  end.
  cbn iota.
  rewrite slice_imm13_12_1, (extract_concat_high 12 1), extract_all.
  rewrite slice_imm12_11, slice_imm12_9_4, slice_imm12_3_0, slice_imm12_10.
  rewrite !reg_encoding_id, bop_encoding.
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

Local Lemma bop_decoding_matches op : Sail.encdec_bop_backwards_matches (bop_funct3 op) = true.
Proof. destruct op; vm_compute; reflexivity. Qed.

Local Lemma bop_decoding_id op :
  Sail.encdec_bop_backwards (bop_funct3 op) = ST.returnM op.
Proof. destruct op; vm_compute; reflexivity. Qed.

Local Lemma branch_not_zicbop op imm12 rs1 rs2 :
  @eq_vec 15 (@subrange_vec_dec 32 (encode_branch op imm12 rs1 rs2) 14 0)
    (Z_to_bv 15 0x6013) = false.
Proof.
  apply eq_vec_false_iff. rewrite (sail_low15 32).
  unfold encode_branch.
  low_concat 1%N 31%N. low_concat 6%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. rewrite extract_all.
  intro He. apply (f_equal (bv_extract 0 7)) in He.
  rewrite (extract_concat_low 3 12), (extract_concat_low 4 8),
    (extract_concat_low 1 7), extract_all in He by lia.
  apply (f_equal bv_unsigned) in He. discriminate He.
Qed.

Local Lemma branch_not_ntl op imm12 rs1 rs2 :
  @eq_vec 20 (@subrange_vec_dec 32 (encode_branch op imm12 rs1 rs2) 19 0)
    (Z_to_bv 20 0x33) = false.
Proof.
  apply eq_vec_false_iff. rewrite (sail_low20 32).
  unfold encode_branch.
  low_concat 1%N 31%N. low_concat 6%N 25%N. low_concat 5%N 20%N.
  rewrite extract_all.
  intro He. apply (f_equal (bv_extract 0 7)) in He.
  rewrite (extract_concat_low 5 15), (extract_concat_low 3 12),
    (extract_concat_low 4 8), (extract_concat_low 1 7), extract_all in He by lia.
  apply (f_equal bv_unsigned) in He. discriminate He.
Qed.

Local Lemma pause_disabled : Sail.currentlyEnabled ST.Ext_Zihintpause = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Local Lemma lp_disabled : Sail.currentlyEnabled ST.Ext_Zicfilp = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Local Lemma bind_return {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.

Local Lemma and_boolM_false (m : ST.M bool) :
  ST.Defs.and_boolM (ST.returnM false) m = ST.returnM false.
Proof. reflexivity. Qed.

Local Ltac reduce_return := rewrite bind_return at 1; cbn beta iota zeta.

Local Ltac select_branch_guard flag solve_guard :=
  lazymatch goal with
  | |- ?bind (if ?test then _ else _) _ = _ =>
    let Htest := fresh in
    assert (Htest : test = flag) by solve_guard;
    rewrite Htest at 1; clear Htest; cbn beta iota zeta
  end.

Local Ltac simplify_opcode :=
  rewrite (sail_low7 32), encode_branch_opcode;
  match goal with
  | |- context [@eq_vec ?width ?opcode ?literal] =>
    let n := eval compute in width in constr_eq n 7%Z;
    let flag := eval vm_compute in (@eq_vec width opcode literal) in
    let H := fresh in
    assert (H : @eq_vec width opcode literal = flag) by (vm_compute; reflexivity);
    rewrite H; try rewrite !Bool.andb_false_r
  end.

Theorem sail_decode_branch op (imm12 : bv 12) (rs1 rs2 : reg_id) :
  Sail.ext_decode (encode_branch op imm12 rs1 rs2) =
    ST.returnM (ST.BTYPE (bv_concat 13 imm12 (Z_to_bv 1 0), ST.Regidx rs2, ST.Regidx rs1, op)).
Proof.
  unfold Sail.ext_decode, Sail.encdec_backwards. cbn beta zeta.
  select_branch_guard false ltac:(rewrite branch_not_zicbop, !Bool.andb_false_r; reflexivity).
  reduce_return.
  select_branch_guard false ltac:(rewrite branch_not_ntl, !Bool.andb_false_r; reflexivity).
  reduce_return.
  rewrite pause_disabled at 1. rewrite and_boolM_false at 1. reduce_return.
  rewrite lp_disabled at 1. rewrite and_boolM_false at 1. reduce_return.
  select_branch_guard false ltac:(rewrite (sail_low7 32), encode_branch_opcode,
    reg_decoding_matches; vm_compute; reflexivity).
  reduce_return.
  do 2 (select_branch_guard false ltac:(simplify_opcode; reflexivity); reduce_return).
  select_branch_guard true ltac:(simplify_opcode;
    rewrite sail_slice_rs2, sail_slice_rs1, sail_slice_funct3,
      encode_branch_rs2, encode_branch_rs1, encode_branch_funct3,
      !reg_decoding_matches, bop_decoding_matches; reflexivity).
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = _ =>
    let H := fresh in
    assert (H : body = ST.returnM (Some
      (ST.BTYPE (bv_concat 13 imm12 (Z_to_bv 1 0), ST.Regidx rs2, ST.Regidx rs1, op)))) by
      (rewrite sail_slice_rs2, sail_slice_rs1, sail_slice_funct3,
        slice_w32_31, slice_w32_7, slice_w32_30_25, slice_w32_11_8,
        encode_branch_rs2, encode_branch_rs1, encode_branch_funct3,
        encode_branch_b12, encode_branch_b11, encode_branch_b10_5, encode_branch_b4_1,
        !reg_decoding_id, bop_decoding_id;
       apply (f_equal (fun imm => ST.returnM (Some
         (ST.BTYPE (imm, ST.Regidx rs2, ST.Regidx rs1, op)))));
       apply reconstruct_imm13_left; reflexivity);
    rewrite H at 1; reflexivity
  end.
Qed.

Theorem branch_decode_agrees op (imm12 : bv 12) (rs1 rs2 : reg_id) :
  decode32 (encode_branch op imm12 rs1 rs2) =
    Some (I_Branch (vm_bop op) rs1 rs2 (sext64 (bv_concat 13 imm12 (Z_to_bv 1 0)))) /\
  Sail.ext_decode (encode_branch op imm12 rs1 rs2) =
    ST.returnM (ST.BTYPE (bv_concat 13 imm12 (Z_to_bv 1 0), ST.Regidx rs2, ST.Regidx rs1, op)).
Proof.
  split; [apply vm_decode_branch | apply sail_decode_branch].
Qed.

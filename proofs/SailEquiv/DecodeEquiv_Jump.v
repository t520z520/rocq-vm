From Stdlib Require Import ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailWordOps Bitfield ExecEquiv_Branch.

Open Scope Z_scope.

(** * Encoding of JAL and JALR

    JAL keeps the 20 high immediate bits in a 21-bit decoded immediate whose
    low bit is zero, mirroring the branch encoding.  JALR carries a signed
    12-bit immediate in the I-type format with funct3 = 0. *)

Definition encode_jal (imm20 : bv 20) (rd : reg_id) : word32 :=
  bv_concat 32 (bv_extract 19 1 imm20)
    (bv_concat 31 (bv_extract 0 10 imm20)
      (bv_concat 21 (bv_extract 10 1 imm20)
        (bv_concat 20 (bv_extract 11 8 imm20)
          (bv_concat 12 rd (Z_to_bv 7 0x6F))))).

Definition encode_jalr (imm12 : bv 12) (rs1 rd : reg_id) : word32 :=
  bv_concat 32 imm12
    (bv_concat 20 rs1
      (bv_concat 15 (Z_to_bv 3 0)
        (bv_concat 12 rd (Z_to_bv 7 0x67)))).

Local Ltac low_concat n m := rewrite (extract_concat_low n m) by lia.
Local Ltac high_concat n m := rewrite (extract_concat_high n m); apply extract_all.

(** ** JAL field extraction *)

Lemma encode_jal_opcode imm20 rd :
  bv_extract 0 7 (encode_jal imm20 rd) = Z_to_bv 7 0x6F.
Proof.
  unfold encode_jal.
  low_concat 1%N 31%N. low_concat 10%N 21%N. low_concat 1%N 20%N.
  low_concat 8%N 12%N. low_concat 5%N 7%N. apply extract_all.
Qed.

Lemma encode_jal_rd imm20 rd :
  bv_extract 7 5 (encode_jal imm20 rd) = rd.
Proof.
  unfold encode_jal.
  low_concat 1%N 31%N. low_concat 10%N 21%N. low_concat 1%N 20%N.
  low_concat 8%N 12%N. high_concat 5%N 7%N.
Qed.

Lemma encode_jal_b19_12 imm20 rd :
  bv_extract 12 8 (encode_jal imm20 rd) = bv_extract 11 8 imm20.
Proof.
  unfold encode_jal.
  low_concat 1%N 31%N. low_concat 10%N 21%N. low_concat 1%N 20%N.
  high_concat 8%N 12%N.
Qed.

Lemma encode_jal_b11 imm20 rd :
  bv_extract 20 1 (encode_jal imm20 rd) = bv_extract 10 1 imm20.
Proof.
  unfold encode_jal.
  low_concat 1%N 31%N. low_concat 10%N 21%N. high_concat 1%N 20%N.
Qed.

Lemma encode_jal_b10_1 imm20 rd :
  bv_extract 21 10 (encode_jal imm20 rd) = bv_extract 0 10 imm20.
Proof.
  unfold encode_jal.
  low_concat 1%N 31%N. high_concat 10%N 21%N.
Qed.

Lemma encode_jal_b20 imm20 rd :
  bv_extract 31 1 (encode_jal imm20 rd) = bv_extract 19 1 imm20.
Proof.
  unfold encode_jal.
  high_concat 1%N 31%N.
Qed.

(** ** JALR field extraction *)

Lemma encode_jalr_opcode imm12 rs1 rd :
  bv_extract 0 7 (encode_jalr imm12 rs1 rd) = Z_to_bv 7 0x67.
Proof.
  unfold encode_jalr.
  low_concat 12%N 20%N. low_concat 5%N 15%N. low_concat 3%N 12%N.
  low_concat 5%N 7%N. apply extract_all.
Qed.

Lemma encode_jalr_rd imm12 rs1 rd :
  bv_extract 7 5 (encode_jalr imm12 rs1 rd) = rd.
Proof.
  unfold encode_jalr.
  low_concat 12%N 20%N. low_concat 5%N 15%N. low_concat 3%N 12%N.
  high_concat 5%N 7%N.
Qed.

Lemma encode_jalr_funct3 imm12 rs1 rd :
  bv_extract 12 3 (encode_jalr imm12 rs1 rd) = Z_to_bv 3 0.
Proof.
  unfold encode_jalr.
  low_concat 12%N 20%N. low_concat 5%N 15%N. high_concat 3%N 12%N.
Qed.

Lemma encode_jalr_rs1 imm12 rs1 rd :
  bv_extract 15 5 (encode_jalr imm12 rs1 rd) = rs1.
Proof.
  unfold encode_jalr.
  low_concat 12%N 20%N. high_concat 5%N 15%N.
Qed.

Lemma encode_jalr_imm imm12 rs1 rd :
  bv_extract 20 12 (encode_jalr imm12 rs1 rd) = imm12.
Proof.
  unfold encode_jalr.
  high_concat 12%N 20%N.
Qed.

(** ** Immediate reconstruction

    The decoder permutes the JAL immediate bits; the following lemma states
    that the permutation is a bijection on the 20 high bits. *)

Local Lemma extract_extract n i k s w (x : bv n) :
  (s + w <= k)%N ->
  bv_extract s w (bv_extract i k x) = bv_extract (i + s) w x.
Proof.
  intro Hsw. apply bv_eq, Z.bits_inj. intro j.
  destruct (Z_lt_ge_dec j 0) as [Hneg|Hnonneg].
  - now rewrite !Z.testbit_neg_r.
  - rewrite !bv_extract_unsigned. unfold bv_wrap, bv_modulus.
    destruct (Z_lt_ge_dec j (Z.of_N w)) as [Hj|Hj].
    + rewrite !Z.mod_pow2_bits_low by lia.
      rewrite !Z.shiftr_spec by lia.
      rewrite Z.mod_pow2_bits_low by lia.
      rewrite !Z.shiftr_spec by lia.
      f_equal. rewrite N2Z.inj_add. ring.
    + rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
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

Local Lemma concat_split_bv9 (x : bv 9) :
  bv_concat 9 (bv_extract 8 1 x) (bv_extract 0 8 x) = x.
Proof. exact (concat_extract_split 1%N 8%N x). Qed.

Local Lemma concat_split_bv10 (x : bv 10) :
  bv_concat 10 (bv_extract 1 9 x) (bv_extract 0 1 x) = x.
Proof. exact (concat_extract_split 9%N 1%N x). Qed.

Local Lemma concat_split_bv20 (x : bv 20) :
  bv_concat 20 (bv_extract 10 10 x) (bv_extract 0 10 x) = x.
Proof. exact (concat_extract_split 10%N 10%N x). Qed.

Local Lemma split_jal_high (x : bv 20) :
  bv_concat 9 (bv_extract 19 1 x) (bv_extract 11 8 x) =
    bv_extract 11 9 x.
Proof.
  rewrite <- (concat_split_bv9 (bv_extract 11 9 x)).
  assert (H8 : bv_extract 8 1 (bv_extract 11 9 x) = bv_extract 19 1 x).
  { apply extract_extract. lia. }
  assert (H0 : bv_extract 0 8 (bv_extract 11 9 x) = bv_extract 11 8 x).
  { apply extract_extract. lia. }
  rewrite H8, H0. reflexivity.
Qed.

Local Lemma reconstruct_imm20_core (x : bv 20) :
  bv_concat 10
    (bv_concat 9 (bv_extract 19 1 x) (bv_extract 11 8 x))
    (bv_extract 10 1 x) = bv_extract 10 10 x.
Proof.
  rewrite split_jal_high.
  rewrite <- (concat_split_bv10 (bv_extract 10 10 x)).
  assert (H1 : bv_extract 1 9 (bv_extract 10 10 x) = bv_extract 11 9 x).
  { apply extract_extract. lia. }
  assert (H0 : bv_extract 0 1 (bv_extract 10 10 x) = bv_extract 10 1 x).
  { apply extract_extract. lia. }
  rewrite H1, H0. reflexivity.
Qed.

Local Lemma reconstruct_imm20 (x : bv 20) :
  bv_concat 20
    (bv_concat 10
      (bv_concat 9 (bv_extract 19 1 x) (bv_extract 11 8 x))
      (bv_extract 10 1 x))
    (bv_extract 0 10 x) = x.
Proof.
  transitivity (bv_concat 20 (bv_extract 10 10 x) (bv_extract 0 10 x)).
  - apply (f_equal (fun t => bv_concat 20 t (bv_extract 0 10 x))).
    apply reconstruct_imm20_core.
  - apply concat_split_bv20.
Qed.

Local Lemma reconstruct_imm21 (x : bv 20) :
  bv_concat 21 (bv_extract 19 1 x)
    (bv_concat 20 (bv_extract 11 8 x)
      (bv_concat 12 (bv_extract 10 1 x)
        (bv_concat 11 (bv_extract 0 10 x) (Z_to_bv 1 0)))) =
  bv_concat 21 x (Z_to_bv 1 0).
Proof.
  transitivity (bv_concat 21
    (bv_concat 20
      (bv_concat 10
        (bv_concat 9 (bv_extract 19 1 x) (bv_extract 11 8 x))
        (bv_extract 10 1 x))
      (bv_extract 0 10 x))
    (Z_to_bv 1 0)).
  - apply bv_eq.
    repeat (rewrite bv_concat_unsigned at 1; [rewrite lor_shift_add | reflexivity]).
    change (bv_unsigned (Z_to_bv 1 0)) with 0.
    change (2 ^ Z.of_N 1) with 2.
    change (2 ^ Z.of_N 8) with 256.
    change (2 ^ Z.of_N 9) with 512.
    change (2 ^ Z.of_N 10) with 1024.
    change (2 ^ Z.of_N 11) with 2048.
    change (2 ^ Z.of_N 12) with 4096.
    change (2 ^ Z.of_N 19) with 524288.
    change (2 ^ Z.of_N 20) with 1048576.
    change (2 ^ Z.of_N 21) with 2097152.
    ring.
  - rewrite reconstruct_imm20. reflexivity.
Qed.

Local Lemma reconstruct_imm21_sail (x : bv 20) :
  bv_concat 21
    (bv_concat 20
      (bv_concat 10
        (bv_concat 9 (bv_extract 19 1 x) (bv_extract 11 8 x))
        (bv_extract 10 1 x))
      (bv_extract 0 10 x))
    (Z_to_bv 1 0) = bv_concat 21 x (Z_to_bv 1 0).
Proof.
  rewrite reconstruct_imm20. reflexivity.
Qed.

(** ** Handwritten decoder *)

Theorem vm_decode_jal imm20 rd :
  decode32 (encode_jal imm20 rd) =
    Some (I_JAL rd (sext64 (bv_concat 21 imm20 (Z_to_bv 1 0)))).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_jal_opcode.
  change (bv_unsigned (Z_to_bv 7 0x6F)) with 0x6F.
  cbn iota. unfold imm_J.
  rewrite encode_jal_rd, encode_jal_b20, encode_jal_b10_1, encode_jal_b11,
    encode_jal_b19_12, reconstruct_imm21.
  reflexivity.
Qed.

Theorem vm_decode_jalr imm12 rs1 rd :
  decode32 (encode_jalr imm12 rs1 rd) =
    Some (I_JALR rd rs1 (sext64 imm12)).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_jalr_opcode.
  change (bv_unsigned (Z_to_bv 7 0x67)) with 0x67.
  cbn iota. unfold imm_I.
  rewrite encode_jalr_funct3, encode_jalr_rd, encode_jalr_rs1, encode_jalr_imm.
  cbv iota beta zeta.
  change (bv_unsigned (Z_to_bv 3 0) =? 0) with true.
  cbn iota.
  reflexivity.
Qed.

(** ** Sail decoder *)

Local Ltac solve_slice :=
  unfold subrange_vec_dec;
  rewrite autocast_refl;
  unfold to_word_idx;
  rewrite MachineWord.cast_idx_refl;
  reflexivity.

Local Lemma slice_imm21_0 (x : mword 21) : subrange_vec_dec x 0 0 = bv_extract 0 1 x.
Proof. solve_slice. Qed.

Local Lemma slice_imm21_20_1 (x : mword 21) : subrange_vec_dec x 20 1 = bv_extract 1 20 x.
Proof. solve_slice. Qed.

Local Lemma slice_imm21_20 (x : mword 21) : subrange_vec_dec x 20 20 = bv_extract 20 1 x.
Proof. solve_slice. Qed.

Local Lemma slice_imm20_19 (x : mword 20) : subrange_vec_dec x 19 19 = bv_extract 19 1 x.
Proof. solve_slice. Qed.

Local Lemma slice_imm20_9_0 (x : mword 20) : subrange_vec_dec x 9 0 = bv_extract 0 10 x.
Proof. solve_slice. Qed.

Local Lemma slice_imm20_10 (x : mword 20) : subrange_vec_dec x 10 10 = bv_extract 10 1 x.
Proof. solve_slice. Qed.

Local Lemma slice_imm20_18_11 (x : mword 20) : subrange_vec_dec x 18 11 = bv_extract 11 8 x.
Proof. solve_slice. Qed.

Local Lemma slice_imm21_19_12 (x : mword 21) : subrange_vec_dec x 19 12 = bv_extract 12 8 x.
Proof. solve_slice. Qed.

Local Lemma slice_imm21_11 (x : mword 21) : subrange_vec_dec x 11 11 = bv_extract 11 1 x.
Proof. solve_slice. Qed.

Local Lemma slice_imm21_10_1 (x : mword 21) : subrange_vec_dec x 10 1 = bv_extract 1 10 x.
Proof. solve_slice. Qed.

Local Lemma slice_w32_14_0 (x : mword 32) : subrange_vec_dec x 14 0 = bv_extract 0 15 x.
Proof. solve_slice. Qed.

Local Lemma slice_w32_19_0 (x : mword 32) : subrange_vec_dec x 19 0 = bv_extract 0 20 x.
Proof. solve_slice. Qed.

Local Lemma slice32_31 (x : mword 32) : subrange_vec_dec x 31 31 = @bv_extract 32 31 1 x.
Proof. solve_slice. Qed.

Local Lemma slice32_30_21 (x : mword 32) : subrange_vec_dec x 30 21 = @bv_extract 32 21 10 x.
Proof. solve_slice. Qed.

Local Lemma slice32_19_12 (x : mword 32) : subrange_vec_dec x 19 12 = @bv_extract 32 12 8 x.
Proof. solve_slice. Qed.

Local Lemma slice32_20 (x : mword 32) : subrange_vec_dec x 20 20 = @bv_extract 32 20 1 x.
Proof. solve_slice. Qed.

Local Lemma slice32_11_7 (x : mword 32) : subrange_vec_dec x 11 7 = @bv_extract 32 7 5 x.
Proof. solve_slice. Qed.

Local Lemma slice32_19_15 (x : mword 32) : subrange_vec_dec x 19 15 = @bv_extract 32 15 5 x.
Proof. solve_slice. Qed.

Local Lemma slice32_14_12 (x : mword 32) : subrange_vec_dec x 14 12 = @bv_extract 32 12 3 x.
Proof. solve_slice. Qed.

Local Lemma slice32_31_20 (x : mword 32) : subrange_vec_dec x 31 20 = @bv_extract 32 20 12 x.
Proof. solve_slice. Qed.

Local Lemma slice32_low7 (x : mword 32) : subrange_vec_dec x 6 0 = @bv_extract 32 0 7 x.
Proof. solve_slice. Qed.

Local Lemma reg_encoding_id (r : reg_id) :
  Sail.encdec_reg_forwards (ST.Regidx r) = r.
Proof.
  change (bv_zero_extend 5 r = r).
  apply bv_eq. now rewrite bv_zero_extend_unsigned by lia.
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
  rewrite slice32_low7;
  match goal with
  | |- context [@eq_vec ?width ?opcode ?literal] =>
    let n := eval compute in width in constr_eq n 7%Z;
    let flag := eval vm_compute in (@eq_vec width opcode literal) in
    let H := fresh in
    assert (H : @eq_vec width opcode literal = flag) by (vm_compute; reflexivity);
    rewrite H; try rewrite !Bool.andb_false_r
  end.

Local Lemma uop_not_jal imm20 rd :
  Sail.encdec_uop_backwards_matches (bv_extract 0 7 (encode_jal imm20 rd)) = false.
Proof.
  rewrite encode_jal_opcode. vm_compute. reflexivity.
Qed.

Local Lemma uop_not_jalr imm12 rs1 rd :
  Sail.encdec_uop_backwards_matches (bv_extract 0 7 (encode_jalr imm12 rs1 rd)) = false.
Proof.
  rewrite encode_jalr_opcode. vm_compute. reflexivity.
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
    + rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Local Lemma low15_low7_32 (x : mword 32) :
  bv_extract 0 7 (bv_extract 0 15 x) = bv_extract 0 7 x.
Proof.
  change (bv_extract 0 7 (bv_extract 0 15 (x : bv 32)) = bv_extract 0 7 (x : bv 32)).
  apply extract_low_extract. lia.
Qed.

Local Lemma low20_low7_32 (x : mword 32) :
  bv_extract 0 7 (bv_extract 0 20 x) = bv_extract 0 7 x.
Proof.
  change (bv_extract 0 7 (bv_extract 0 20 (x : bv 32)) = bv_extract 0 7 (x : bv 32)).
  apply extract_low_extract. lia.
Qed.

Local Lemma jal_not_zicbop imm20 rd :
  @eq_vec 15 (@subrange_vec_dec 32 (encode_jal imm20 rd) 14 0)
    (Z_to_bv 15 0x6013) = false.
Proof.
  apply eq_vec_false_iff.
  rewrite (slice_w32_14_0 (encode_jal imm20 rd)).
  intro He. apply (f_equal (fun w : bv 15 => bv_extract 0 7 w)) in He.
  rewrite (low15_low7_32 (encode_jal imm20 rd)) in He.
  rewrite encode_jal_opcode in He.
  apply (f_equal bv_unsigned) in He. vm_compute in He. discriminate He.
Qed.

Local Lemma jal_not_ntl imm20 rd :
  @eq_vec 20 (@subrange_vec_dec 32 (encode_jal imm20 rd) 19 0)
    (Z_to_bv 20 0x33) = false.
Proof.
  apply eq_vec_false_iff.
  rewrite (slice_w32_19_0 (encode_jal imm20 rd)).
  intro He. apply (f_equal (fun w : bv 20 => bv_extract 0 7 w)) in He.
  rewrite (low20_low7_32 (encode_jal imm20 rd)) in He.
  rewrite encode_jal_opcode in He.
  apply (f_equal bv_unsigned) in He. vm_compute in He. discriminate He.
Qed.

Local Lemma jalr_not_zicbop imm12 rs1 rd :
  @eq_vec 15 (@subrange_vec_dec 32 (encode_jalr imm12 rs1 rd) 14 0)
    (Z_to_bv 15 0x6013) = false.
Proof.
  apply eq_vec_false_iff.
  rewrite (slice_w32_14_0 (encode_jalr imm12 rs1 rd)).
  intro He. apply (f_equal (fun w : bv 15 => bv_extract 0 7 w)) in He.
  rewrite (low15_low7_32 (encode_jalr imm12 rs1 rd)) in He.
  rewrite encode_jalr_opcode in He.
  apply (f_equal bv_unsigned) in He. vm_compute in He. discriminate He.
Qed.

Local Lemma jalr_not_ntl imm12 rs1 rd :
  @eq_vec 20 (@subrange_vec_dec 32 (encode_jalr imm12 rs1 rd) 19 0)
    (Z_to_bv 20 0x33) = false.
Proof.
  apply eq_vec_false_iff.
  rewrite (slice_w32_19_0 (encode_jalr imm12 rs1 rd)).
  intro He. apply (f_equal (fun w : bv 20 => bv_extract 0 7 w)) in He.
  rewrite (low20_low7_32 (encode_jalr imm12 rs1 rd)) in He.
  rewrite encode_jalr_opcode in He.
  apply (f_equal bv_unsigned) in He. vm_compute in He. discriminate He.
Qed.

Local Lemma pause_disabled : Sail.currentlyEnabled ST.Ext_Zihintpause = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Theorem sail_decode_jal imm20 rd :
  Sail.ext_decode (encode_jal imm20 rd) =
    ST.returnM (ST.JAL (bv_concat 21 imm20 (Z_to_bv 1 0), ST.Regidx rd)).
Proof.
  unfold Sail.ext_decode, Sail.encdec_backwards. cbn beta zeta.
  select_branch_guard false ltac:(
    rewrite jal_not_zicbop, !Bool.andb_false_r; reflexivity).
  reduce_return.
  select_branch_guard false ltac:(
    rewrite jal_not_ntl, !Bool.andb_false_r; reflexivity).
  reduce_return.
  rewrite pause_disabled at 1. rewrite and_boolM_false at 1. reduce_return.
  rewrite lp_disabled at 1. rewrite and_boolM_false at 1. reduce_return.
  select_branch_guard false ltac:(
    rewrite slice32_11_7, encode_jal_rd, reg_decoding_matches;
    rewrite slice32_low7, uop_not_jal;
    cbn; reflexivity).
  reduce_return.
  select_branch_guard true ltac:(
    rewrite slice32_11_7, encode_jal_rd, reg_decoding_matches;
    rewrite slice32_low7, encode_jal_opcode;
    vm_compute; reflexivity).
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = _ =>
    let H := fresh in
    assert (H : body = ST.returnM (Some
      (ST.JAL (bv_concat 21 imm20 (Z_to_bv 1 0), ST.Regidx rd)))) by
      (rewrite slice32_31, slice32_30_21, slice32_19_12,
        slice32_20, slice32_11_7,
        encode_jal_b20, encode_jal_b10_1, encode_jal_b19_12,
        encode_jal_b11, encode_jal_rd, !reg_decoding_id;
       apply (f_equal (fun imm => ST.returnM (Some (ST.JAL (imm, ST.Regidx rd)))));
       apply reconstruct_imm21_sail);
    rewrite H at 1; reflexivity
  end.
Qed.

Theorem sail_decode_jalr imm12 rs1 rd :
  Sail.ext_decode (encode_jalr imm12 rs1 rd) =
    ST.returnM (ST.JALR (imm12, ST.Regidx rs1, ST.Regidx rd)).
Proof.
  unfold Sail.ext_decode, Sail.encdec_backwards. cbn beta zeta.
  select_branch_guard false ltac:(
    rewrite jalr_not_zicbop, !Bool.andb_false_r; reflexivity).
  reduce_return.
  select_branch_guard false ltac:(
    rewrite jalr_not_ntl, !Bool.andb_false_r; reflexivity).
  reduce_return.
  rewrite pause_disabled at 1. rewrite and_boolM_false at 1. reduce_return.
  rewrite lp_disabled at 1. rewrite and_boolM_false at 1. reduce_return.
  select_branch_guard false ltac:(
    rewrite slice32_11_7, encode_jalr_rd, reg_decoding_matches;
    rewrite slice32_low7, uop_not_jalr;
    cbn; reflexivity).
  reduce_return.
  select_branch_guard false ltac:(
    rewrite slice32_11_7, encode_jalr_rd, reg_decoding_matches;
    rewrite slice32_low7, encode_jalr_opcode;
    vm_compute; reflexivity).
  reduce_return.
  select_branch_guard true ltac:(
    rewrite slice32_11_7, slice32_19_15, slice32_14_12,
      encode_jalr_rd, encode_jalr_rs1, encode_jalr_funct3,
      !reg_decoding_matches;
    rewrite slice32_low7, encode_jalr_opcode;
    vm_compute; reflexivity).
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = _ =>
    let H := fresh in
    assert (H : body = ST.returnM (Some
      (ST.JALR (imm12, ST.Regidx rs1, ST.Regidx rd)))) by
      (rewrite slice32_31_20, encode_jalr_imm,
        slice32_19_15, slice32_11_7,
        encode_jalr_rs1, encode_jalr_rd,
        !reg_decoding_id; reflexivity);
    rewrite H at 1; reflexivity
  end.
Qed.

(** ** Sail encoder *)

Theorem sail_encode_jal imm20 rd :
  Sail.encdec_forwards
    (ST.JAL (bv_concat 21 imm20 (Z_to_bv 1 0), ST.Regidx rd)) =
    ST.returnM (encode_jal imm20 rd).
Proof.
  unfold Sail.encdec_forwards. cbn iota.
  rewrite slice_imm21_0, (extract_concat_low 20 1) by lia. rewrite extract_all.
  match goal with
  | |- context [if ?c then _ else _] =>
    replace c with true by (vm_compute; reflexivity)
  end.
  cbn iota.
  rewrite slice_imm21_20_1, (extract_concat_high 20 1), extract_all.
  rewrite slice_imm20_19, slice_imm20_9_0, slice_imm20_10, slice_imm20_18_11.
  rewrite reg_encoding_id.
  reflexivity.
Qed.

Theorem sail_encode_jalr imm12 rs1 rd :
  Sail.encdec_forwards (ST.JALR (imm12, ST.Regidx rs1, ST.Regidx rd)) =
    ST.returnM (encode_jalr imm12 rs1 rd).
Proof.
  unfold Sail.encdec_forwards. cbn iota.
  rewrite !reg_encoding_id. reflexivity.
Qed.

(** ** Combined agreement *)

Theorem jump_decode_agrees_jal imm20 rd :
  decode32 (encode_jal imm20 rd) =
    Some (I_JAL rd (sext64 (bv_concat 21 imm20 (Z_to_bv 1 0)))) /\
  Sail.ext_decode (encode_jal imm20 rd) =
    ST.returnM (ST.JAL (bv_concat 21 imm20 (Z_to_bv 1 0), ST.Regidx rd)).
Proof. split; [apply vm_decode_jal | apply sail_decode_jal]. Qed.

Theorem jump_decode_agrees_jalr imm12 rs1 rd :
  decode32 (encode_jalr imm12 rs1 rd) =
    Some (I_JALR rd rs1 (sext64 imm12)) /\
  Sail.ext_decode (encode_jalr imm12 rs1 rd) =
    ST.returnM (ST.JALR (imm12, ST.Regidx rs1, ST.Regidx rd)).
Proof. split; [apply vm_decode_jalr | apply sail_decode_jalr]. Qed.

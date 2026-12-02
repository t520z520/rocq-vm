From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailWordOps Bitfield ExecEquiv_Upper.

Open Scope Z_scope.
Local Set Printing Depth 8.

Definition uop_opcode (op : ST.uop) : bv 7 :=
  Z_to_bv 7 (match op with
  | ST.LUI => 0x37
  | ST.AUIPC => 0x17
  end).

Definition encode_upper (op : ST.uop) (imm : bv 20) (rd : reg_id) : word32 :=
  bv_concat 32 imm (bv_concat 12 rd (uop_opcode op)).

Definition vm_upper (op : ST.uop) (rd : reg_id) (imm : word64) : Instr :=
  match op with
  | ST.LUI => I_LUI rd imm
  | ST.AUIPC => I_AUIPC rd imm
  end.

Local Ltac low_concat n m :=
  rewrite (extract_concat_low n m) by lia.
Local Ltac high_concat n m :=
  rewrite (extract_concat_high n m); apply extract_all.

Lemma encode_upper_opcode op imm rd :
  bv_extract 0 7 (encode_upper op imm rd) = uop_opcode op.
Proof.
  unfold encode_upper.
  low_concat 20%N 12%N. low_concat 5%N 7%N.
  apply extract_all.
Qed.

Lemma encode_upper_rd op imm rd :
  bv_extract 7 5 (encode_upper op imm rd) = rd.
Proof.
  unfold encode_upper.
  low_concat 20%N 12%N.
  high_concat 5%N 7%N.
Qed.

Lemma encode_upper_imm op imm rd :
  bv_extract 12 20 (encode_upper op imm rd) = imm.
Proof.
  unfold encode_upper.
  high_concat 20%N 12%N.
Qed.

Theorem vm_decode_upper op (imm : bv 20) (rd : reg_id) :
  decode32 (encode_upper op imm rd) = Some (vm_upper op rd (upper_imm imm)).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_upper_opcode.
  unfold imm_U.
  rewrite encode_upper_rd, encode_upper_imm.
  destruct op.
  - change (bv_unsigned (uop_opcode ST.LUI)) with 0x37.
    cbn iota. reflexivity.
  - change (bv_unsigned (uop_opcode ST.AUIPC)) with 0x17.
    cbn iota. reflexivity.
Qed.

Local Lemma reg_encoding_id (r : reg_id) :
  Sail.encdec_reg_forwards (ST.Regidx r) = r.
Proof.
  change (bv_zero_extend 5 r = r).
  apply bv_eq. now rewrite bv_zero_extend_unsigned by lia.
Qed.

Theorem sail_encode_upper op (imm : bv 20) (rd : reg_id) :
  Sail.encdec_forwards (ST.UTYPE (imm, ST.Regidx rd, op)) =
    ST.returnM (encode_upper op imm rd).
Proof.
  destruct op; unfold Sail.encdec_forwards; cbn iota;
    rewrite !reg_encoding_id; reflexivity.
Qed.

Local Lemma sail_slice_imm20 (x : mword 32) :
  subrange_vec_dec x 31 12 = bv_extract 12 20 x.
Proof.
  unfold subrange_vec_dec.
  rewrite TypeCasts.autocast_refl.
  unfold to_word_idx.
  rewrite MachineWord.cast_idx_refl.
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

Local Lemma upper_low_mod128 k (Hk : (7 <= k)%N) op imm rd :
  bv_unsigned (bv_extract 0 k (encode_upper op imm rd)) mod 128 =
    bv_unsigned (uop_opcode op).
Proof.
  rewrite bv_extract_0_unsigned.
  unfold encode_upper, bv_wrap, bv_modulus.
  rewrite (concat_unsigned_add 20 12), (concat_unsigned_add 5 7).
  replace (2 ^ Z.of_N k) with (2 ^ (Z.of_N k - 7) * 128).
  - assert (Hp : 0 < 2 ^ (Z.of_N k - 7)) by (apply Z.pow_pos_nonneg; lia).
    rewrite <- (Znumtheory.Zmod_div_mod 128 (2 ^ (Z.of_N k - 7) * 128))
      by (try lia; exists (2 ^ (Z.of_N k - 7)); ring).
    change (Z.of_N 12) with 12. change (Z.of_N 7) with 7.
    change (2 ^ 12) with (32 * 128). change (2 ^ 7) with 128.
    replace (bv_unsigned imm * (32 * 128) + (bv_unsigned rd * 128 + bv_unsigned (uop_opcode op)))
      with (bv_unsigned (uop_opcode op) + (bv_unsigned imm * 32 + bv_unsigned rd) * 128) by ring.
    rewrite Z.mod_add by lia.
    apply Z.mod_small.
    destruct op; vm_compute; split; congruence.
  - change 128 with (2 ^ 7). rewrite <- Z.pow_add_r by lia.
    f_equal. lia.
Qed.

Local Lemma upper_not_zicbop op imm rd :
  @eq_vec 15 (@subrange_vec_dec 32 (encode_upper op imm rd) 14 0)
    (Z_to_bv 15 0x6013) = false.
Proof.
  apply eq_vec_false_iff. rewrite (sail_low15 32).
  intro He. apply (f_equal (fun w => bv_unsigned w mod 128)) in He.
  rewrite upper_low_mod128 in He by lia.
  destruct op; vm_compute in He; discriminate He.
Qed.

Local Lemma upper_not_ntl op imm rd :
  @eq_vec 20 (@subrange_vec_dec 32 (encode_upper op imm rd) 19 0)
    (Z_to_bv 20 0x33) = false.
Proof.
  apply eq_vec_false_iff. rewrite (sail_low20 32).
  intro He. apply (f_equal (fun w => bv_unsigned w mod 128)) in He.
  rewrite upper_low_mod128 in He by lia.
  destruct op; vm_compute in He; discriminate He.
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

Local Ltac select_upper_guard flag solve_guard :=
  lazymatch goal with
  | |- ?bind (if ?test then _ else _) _ = _ =>
    let Htest := fresh in
    assert (Htest : test = flag) by solve_guard;
    rewrite Htest at 1; clear Htest; cbn beta iota zeta
  end.

Local Lemma uop_decoding_matches op :
  Sail.encdec_uop_backwards_matches (uop_opcode op) = true.
Proof. destruct op; vm_compute; reflexivity. Qed.

Local Lemma uop_decoding_id op :
  Sail.encdec_uop_backwards (uop_opcode op) = ST.returnM op.
Proof. destruct op; vm_compute; reflexivity. Qed.

Theorem sail_decode_upper op (imm : bv 20) (rd : reg_id) :
  Sail.ext_decode (encode_upper op imm rd) =
    ST.returnM (ST.UTYPE (imm, ST.Regidx rd, op)).
Proof.
  unfold Sail.ext_decode, Sail.encdec_backwards. cbn beta zeta.
  select_upper_guard false ltac:(rewrite upper_not_zicbop, !Bool.andb_false_r; reflexivity).
  reduce_return.
  select_upper_guard false ltac:(rewrite upper_not_ntl, !Bool.andb_false_r; reflexivity).
  reduce_return.
  rewrite pause_disabled at 1. rewrite and_boolM_false at 1. reduce_return.
  rewrite lp_disabled at 1. rewrite and_boolM_false at 1. reduce_return.
  select_upper_guard true ltac:(rewrite (sail_low7 32), encode_upper_opcode,
    reg_decoding_matches, uop_decoding_matches; reflexivity).
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = _ =>
    let H := fresh in
    assert (H : body = ST.returnM (Some (ST.UTYPE (imm, ST.Regidx rd, op)))) by
      (rewrite sail_slice_imm20, sail_slice_rd, (sail_low7 32),
         encode_upper_imm, encode_upper_rd, encode_upper_opcode,
         reg_decoding_id, uop_decoding_id; reflexivity);
    rewrite H at 1; reflexivity
  end.
Qed.

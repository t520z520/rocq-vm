(** * Symbolic instruction words for the Zba register operations *)
From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailWordOps Bitfield
  BExtEquiv_Zba MulEquiv_DecodeFull MemComposition.

Open Scope Z_scope.

Definition zba_register_opcode (uw : bool) : bv 7 :=
  Z_to_bv 7 (if uw then 0x3B else 0x33).

Definition zba_register_funct7 (uw : bool) (shift : bv 2) : bv 7 :=
  Z_to_bv 7 (if (uw && (bv_unsigned shift =? 0))%bool then 0x04 else 0x10).

Definition zba_register_funct3 (shift : bv 2) : bv 3 :=
  bv_concat 3 shift (Z_to_bv 1 0).

Definition encode_zba_register (uw : bool) (shift : bv 2) (rs1 rs2 rd : reg_id) : word32 :=
  bv_concat 32 (zba_register_funct7 uw shift)
    (bv_concat 25 rs2 (bv_concat 20 rs1 (bv_concat 15 (zba_register_funct3 shift)
      (bv_concat 12 rd (zba_register_opcode uw))))).

Local Ltac low_concat n m := rewrite (extract_concat_low n m) by lia.
Local Ltac high_concat n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma encode_zba_register_opcode uw shift rs1 rs2 rd :
  bv_extract 0 7 (encode_zba_register uw shift rs1 rs2 rd) = zba_register_opcode uw.
Proof.
  unfold encode_zba_register. low_concat 7%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. low_concat 3%N 12%N. low_concat 5%N 7%N. apply extract_all.
Qed.

Lemma encode_zba_register_funct7 uw shift rs1 rs2 rd :
  bv_extract 25 7 (encode_zba_register uw shift rs1 rs2 rd) = zba_register_funct7 uw shift.
Proof. unfold encode_zba_register. high_concat 7%N 25%N. Qed.

Lemma encode_zba_register_funct3 uw shift rs1 rs2 rd :
  bv_extract 12 3 (encode_zba_register uw shift rs1 rs2 rd) = zba_register_funct3 shift.
Proof.
  unfold encode_zba_register. low_concat 7%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. high_concat 3%N 12%N.
Qed.

Local Lemma encode_zba_register_rs1 uw shift rs1 rs2 rd :
  bv_extract 15 5 (encode_zba_register uw shift rs1 rs2 rd) = rs1.
Proof.
  unfold encode_zba_register. low_concat 7%N 25%N. low_concat 5%N 20%N.
  high_concat 5%N 15%N.
Qed.

Local Lemma encode_zba_register_rs2 uw shift rs1 rs2 rd :
  bv_extract 20 5 (encode_zba_register uw shift rs1 rs2 rd) = rs2.
Proof. unfold encode_zba_register. low_concat 7%N 25%N. high_concat 5%N 20%N. Qed.

Local Lemma encode_zba_register_rd uw shift rs1 rs2 rd :
  bv_extract 7 5 (encode_zba_register uw shift rs1 rs2 rd) = rd.
Proof.
  unfold encode_zba_register. low_concat 7%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. low_concat 3%N 12%N. high_concat 5%N 7%N.
Qed.

Local Lemma sail_zba_register_small_slices uw shift rs1 rs2 rd :
  let w := encode_zba_register uw shift rs1 rs2 rd in
  @subrange_vec_dec 32 w 12 12 = Z_to_bv 1 0 /\
  @subrange_vec_dec 32 w 14 13 = shift.
Proof.
  intro w. split.
  - assert (Hs : @subrange_vec_dec 32 w 12 12 = bv_extract 12 1 w).
    { unfold subrange_vec_dec. rewrite autocast_refl. unfold to_word_idx.
      rewrite MachineWord.cast_idx_refl. reflexivity. }
    rewrite Hs.
    pose proof (MemComposition.bv_extract_extract 0 1 12 3 32 w ltac:(lia)) as Hslice.
    change (bv_extract 0 1 (bv_extract 12 3 w) = bv_extract 12 1 w) in Hslice.
    rewrite <- Hslice.
    unfold w. rewrite encode_zba_register_funct3. unfold zba_register_funct3.
    low_concat 2%N 1%N. apply extract_all.
  - assert (Hs : @subrange_vec_dec 32 w 14 13 = bv_extract 13 2 w).
    { unfold subrange_vec_dec. rewrite autocast_refl. unfold to_word_idx.
      rewrite MachineWord.cast_idx_refl. reflexivity. }
    rewrite Hs.
    pose proof (MemComposition.bv_extract_extract 1 2 12 3 32 w ltac:(lia)) as Hslice.
    change (bv_extract 1 2 (bv_extract 12 3 w) = bv_extract 13 2 w) in Hslice.
    rewrite <- Hslice.
    unfold w. rewrite encode_zba_register_funct3. unfold zba_register_funct3.
    high_concat 2%N 1%N.
Qed.

Lemma vm_decode_zba_register (uw : bool) shift op rs1 rs2 rd :
  (if uw then vm_brop_zba_rtypeuw shift op else vm_brop_zba_rtype shift op) ->
  decode32 (encode_zba_register uw shift rs1 rs2 rd) = Some (I_Bitmanip op rd rs1 rs2).
Proof.
  destruct uw; cbn beta iota; intro Hkind.
  - destruct Hkind as [[Hs Ho] | [[Hs Ho] | [[Hs Ho] | [Hs Ho]]]]; subst;
      unfold decode32; cbn beta zeta; rewrite encode_zba_register_opcode;
      change (bv_unsigned (zba_register_opcode true)) with 0x3B;
      cbn beta iota zeta;
      rewrite encode_zba_register_funct7, encode_zba_register_funct3,
        encode_zba_register_rs1, encode_zba_register_rs2, encode_zba_register_rd;
      reflexivity.
  - destruct Hkind as [[Hs Ho] | [[Hs Ho] | [Hs Ho]]]; subst;
      unfold decode32; cbn beta zeta; rewrite encode_zba_register_opcode;
      change (bv_unsigned (zba_register_opcode false)) with 0x33;
      cbn beta iota zeta;
      rewrite encode_zba_register_funct7, encode_zba_register_funct3,
        encode_zba_register_rs1, encode_zba_register_rs2, encode_zba_register_rd;
      reflexivity.
Qed.

Local Lemma zba_register_neq_word uw shift rs1 rs2 rd (lit : word32) :
  bv_extract 0 7 lit <> zba_register_opcode uw ->
  @eq_vec 32 (encode_zba_register uw shift rs1 rs2 rd) lit = false.
Proof.
  intros Hneq. apply eq_vec_false_iff. intro Heq.
  apply (f_equal (bv_extract 0 7)) in Heq. rewrite encode_zba_register_opcode in Heq.
  apply Hneq. now symmetry.
Qed.

Local Lemma zba_register_neq_low15 uw shift rs1 rs2 rd (lit : bv 15) :
  bv_extract 0 7 lit <> zba_register_opcode uw ->
  @eq_vec 15 (@subrange_vec_dec 32 (encode_zba_register uw shift rs1 rs2 rd) 14 0) lit = false.
Proof.
  intros Hneq. apply eq_vec_false_iff. rewrite (sail_low15 32).
  intro Heq. apply (f_equal (bv_extract 0 7)) in Heq.
  rewrite MemComposition.bv_extract_extract in Heq by lia.
  change (bv_extract 0 7 (encode_zba_register uw shift rs1 rs2 rd) = bv_extract 0 7 lit) in Heq.
  rewrite encode_zba_register_opcode in Heq. apply Hneq. now symmetry.
Qed.

Local Lemma zba_register_not_zicbop uw shift rs1 rs2 rd :
  @eq_vec 15 (@subrange_vec_dec 32 (encode_zba_register uw shift rs1 rs2 rd) 14 0)
    (Z_to_bv 15 0x6013) = false.
Proof.
  apply zba_register_neq_low15. destruct uw; intro H;
    apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H.
Qed.

Local Lemma zba_currently_enabled :
  Sail.currentlyEnabled ST.Ext_Zba = ST.returnM true.
Proof. vm_compute. reflexivity. Qed.

(** Reduce the guard currently at the head of the same chain used by the
    M decoder. Register fields remain symbolic throughout. *)
Ltac scalar_zba_decode_guard normalize :=
  try rewrite zba_register_not_zicbop;
  try rewrite (sail_low7 32);
  try rewrite sail_slice_funct7;
  try rewrite sail_slice_funct3;
  try rewrite sail_slice_rd;
  try rewrite sail_slice_rs1;
  try rewrite sail_slice_rs2;
  try rewrite encode_zba_register_opcode;
  try rewrite encode_zba_register_funct7;
  try rewrite encode_zba_register_funct3;
  try rewrite encode_zba_register_rd;
  try rewrite encode_zba_register_rs1;
  try rewrite encode_zba_register_rs2;
  try rewrite !(proj1 (sail_zba_register_small_slices _ _ _ _ _));
  try rewrite !(proj2 (sail_zba_register_small_slices _ _ _ _ _));
  try rewrite !MulEquiv_DecodeFull.reg_decoding_matches;
  normalize;
  repeat first
    [ match goal with
      | |- context [@eq_vec 32 (encode_zba_register ?uw ?sh ?x ?y ?d) ?lit] =>
          let H := fresh in
          assert (H : @eq_vec 32 (encode_zba_register uw sh x y d) lit = false)
            by (apply zba_register_neq_word; let E := fresh in intro E;
                apply (f_equal bv_unsigned) in E; vm_compute in E; discriminate E);
          rewrite H; clear H
      end
    | match goal with
      | |- context [@eq_vec 15 (@subrange_vec_dec 32 (encode_zba_register ?uw ?sh ?x ?y ?d) 14 0) ?lit] =>
          let H := fresh in
          assert (H : @eq_vec 15 (@subrange_vec_dec 32
              (encode_zba_register uw sh x y d) 14 0) lit = false)
            by (apply zba_register_neq_low15; let E := fresh in intro E;
                apply (f_equal bv_unsigned) in E; vm_compute in E; discriminate E);
          rewrite H; clear H
      end
    | match goal with
      | |- context [@eq_vec ?width (Z_to_bv ?n ?z) ?lit] =>
          let flag := eval vm_compute in (@eq_vec width (Z_to_bv n z) lit) in
          lazymatch flag with
          | true =>
              let H := fresh in
              assert (H : @eq_vec width (Z_to_bv n z) lit = true)
                by (vm_compute; reflexivity); rewrite H; clear H
          | false =>
              let H := fresh in
              assert (H : @eq_vec width (Z_to_bv n z) lit = false)
                by (vm_compute; reflexivity); rewrite H; clear H
          end
      end
    | match goal with
      | |- context [@eq_vec ?width (zba_register_opcode ?uw) ?lit] =>
          let flag := eval vm_compute in (@eq_vec width (zba_register_opcode uw) lit) in
          lazymatch flag with
          | true =>
              let H := fresh in
              assert (H : @eq_vec width (zba_register_opcode uw) lit = true)
                by (vm_compute; reflexivity); rewrite H; clear H
          | false =>
              let H := fresh in
              assert (H : @eq_vec width (zba_register_opcode uw) lit = false)
                by (vm_compute; reflexivity); rewrite H; clear H
          end
      end
    | match goal with
      | |- context [@eq_vec ?width (zba_register_funct7 ?uw ?sh) ?lit] =>
          let flag := eval vm_compute in (@eq_vec width (zba_register_funct7 uw sh) lit) in
          lazymatch flag with
          | true =>
              let H := fresh in
              assert (H : @eq_vec width (zba_register_funct7 uw sh) lit = true)
                by (vm_compute; reflexivity); rewrite H; clear H
          | false =>
              let H := fresh in
              assert (H : @eq_vec width (zba_register_funct7 uw sh) lit = false)
                by (vm_compute; reflexivity); rewrite H; clear H
          end
      end
    | match goal with
      | |- context [@eq_vec ?width (zba_register_funct3 ?sh) ?lit] =>
          let flag := eval vm_compute in (@eq_vec width (zba_register_funct3 sh) lit) in
          lazymatch flag with
          | true =>
              let H := fresh in
              assert (H : @eq_vec width (zba_register_funct3 sh) lit = true)
                by (vm_compute; reflexivity); rewrite H; clear H
          | false =>
              let H := fresh in
              assert (H : @eq_vec width (zba_register_funct3 sh) lit = false)
                by (vm_compute; reflexivity); rewrite H; clear H
          end
      end ];
  try rewrite !Bool.andb_false_r;
  try rewrite !Bool.andb_false_l;
  try rewrite !Bool.andb_true_r;
  try rewrite !Bool.andb_true_l;
  reflexivity.

Ltac scalar_zba_decode_step_none :=
  etransitivity; [apply MulEquiv_DecodeFull.step_none_left |].

Ltac scalar_zba_decode_peel_false normalize :=
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then _ else _) _ = _ =>
      let H := fresh in
      assert (H : test = false) by (scalar_zba_decode_guard normalize);
      refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test _ _ _ H) _);
      clear H; try scalar_zba_decode_step_none
  end.

Ltac scalar_zba_decode_skip_pause_lp :=
  lazymatch goal with
  | |- ST.Defs.bind
        (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Zihintpause) (ST.returnM ?bp))
        (fun w => ST.Defs.bind
           (if w then _ else
              ST.Defs.bind
                (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Zicfilp) (ST.returnM ?bl))
                (fun w' => if w' then _ else _))
           ?K) = _ =>
      refine (eq_trans (MulEquiv_DecodeFull.skip_pause_lp bp bl _ _ _ K) _)
  end.


Ltac scalar_zba_decode_prefix normalize :=
  unfold Sail.ext_decode, Sail.encdec_backwards; cbn beta zeta;
  scalar_zba_decode_peel_false normalize;
  rewrite MulEquiv_DecodeFull.skip_disabled_ntl at 1; scalar_zba_decode_step_none;
  scalar_zba_decode_skip_pause_lp;
  repeat (scalar_zba_decode_peel_false normalize);
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then _ else _) _ = _ =>
      let H := fresh in
      assert (H : test = true) by (scalar_zba_decode_guard normalize);
      rewrite H at 1; clear H; cbn beta iota zeta
  end.

Ltac scalar_zba_decode_result ins normalize :=
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = _ =>
      let H := fresh in
      assert (H : body = ST.returnM (Some ins));
      [ rewrite sail_slice_rs2, sail_slice_rs1, sail_slice_rd,
          encode_zba_register_rs2, encode_zba_register_rs1, encode_zba_register_rd;
        try rewrite (proj2 (sail_zba_register_small_slices _ _ _ _ _));
        rewrite !MulEquiv_DecodeFull.reg_decoding_id, zba_currently_enabled;
        normalize; reflexivity
      | rewrite H at 1; clear H; reflexivity ]
  end.

Lemma zba_shift_nonzero_of_rtype shift op :
  vm_brop_zba_rtype shift op -> @neq_vec 2 shift zba_sh0 = true.
Proof.
  intros [[Hs _] | [[Hs _] | [Hs _]]]; subst shift; reflexivity.
Qed.

Theorem sail_decode_zba_rtype shift rs1 rs2 rd :
  @neq_vec 2 shift zba_sh0 = true ->
  Sail.ext_decode (encode_zba_register false shift rs1 rs2 rd) =
    ST.returnM (ST.ZBA_RTYPE (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, shift)).
Proof.
  intro Hshift. scalar_zba_decode_prefix ltac:(idtac).
  scalar_zba_decode_result
    (ST.ZBA_RTYPE (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, shift))
    ltac:(change (@neq_vec 2 shift ('b"00") = true) in Hshift; rewrite Hshift).
Qed.

Theorem sail_decode_zba_sh1add rs1 rs2 rd :
  Sail.ext_decode (encode_zba_register false zba_sh1 rs1 rs2 rd) =
    ST.returnM (ST.ZBA_RTYPE (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, zba_sh1)).
Proof. now apply sail_decode_zba_rtype. Qed.

(** * Symbolic generated decode for LR.D *)
From Stdlib Require Import Bool ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailWordOps Bitfield
  MemComposition MulEquiv_DecodeFull ScalarAccessLrEncoding ScalarAccessFpSignDecode.

Open Scope Z_scope.

Local Ltac lr_subrange w high low :=
  let off := eval compute in (Z.to_N low) in
  let width := eval compute in (Z.to_N (high - low + 1)) in
  let H := fresh "Hsubrange" in
  assert (H : @subrange_vec_dec 32 w high low = bv_extract off width w)
    by (unfold subrange_vec_dec; rewrite autocast_refl; unfold to_word_idx;
        rewrite MachineWord.cast_idx_refl; reflexivity);
  rewrite H; clear H.

Local Ltac lr_field high low :=
  match goal with
  | |- context [@subrange_vec_dec 32 ?w high low] => lr_subrange w high low
  end.

Local Ltac lr_reject_slice w off n lit field len Hfield :=
  let lo := eval compute in (N.max off field) in
  let hi := eval compute in (N.min (off + n)%N (field + len)%N) in
  let count := eval compute in (hi - lo)%N in
  lazymatch count with N0 => fail 0 | _ => idtac end;
  let inner := eval compute in (lo - off)%N in
  let fixed_inner := eval compute in (lo - field)%N in
  apply (fp_decoder_slice_mismatch w off n inner count lit ltac:(lia));
  let H := fresh "Hslice" in
  intro H; change (bv_extract lo count w = bv_extract inner count lit) in H;
  let Heq := fresh "Hextract" in
  pose proof (MemComposition.bv_extract_extract fixed_inner count field len 32 w
    ltac:(lia)) as Heq;
  change (bv_extract fixed_inner count (bv_extract field len w) =
    bv_extract lo count w) in Heq;
  rewrite <- Heq, Hfield in H;
  apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H.

Local Lemma scalar_lr_d_not_zicbop aq rl rs1 rd :
  @eq_vec 15 (@subrange_vec_dec 32 (scalar_lr_d_word aq rl rs1 rd) 14 0)
    (Z_to_bv 15 0x6013) = false.
Proof.
  apply eq_vec_false_iff. rewrite (sail_low15 32).
  intro Heq. apply (f_equal (bv_extract 0 7)) in Heq.
  rewrite MemComposition.bv_extract_extract in Heq by lia.
  change (bv_extract 0 7 (scalar_lr_d_word aq rl rs1 rd) =
    bv_extract 0 7 (Z_to_bv 15 0x6013)) in Heq.
  rewrite scalar_lr_d_opcode in Heq.
  apply (f_equal bv_unsigned) in Heq. vm_compute in Heq. discriminate Heq.
Qed.

Local Ltac lr_reject_test :=
  first
  [ solve [rewrite (sail_low7 32), scalar_lr_d_opcode; reflexivity]
  | lazymatch goal with
    | |- (?a && ?b)%bool = false =>
        apply Bool.andb_false_iff;
        first [right; lr_reject_test | left; lr_reject_test]
    | |- (?a || ?b)%bool = false =>
        apply Bool.orb_false_iff; split; lr_reject_test
    | |- @eq_vec ?width (@subrange_vec_dec 32 ?w ?high ?low) ?lit = false =>
        lr_subrange w high low; apply eq_vec_false_iff;
        let off := eval compute in (Z.to_N low) in
        let n := eval compute in (Z.to_N (high - low + 1)) in
        change (bv_extract off n w <> lit);
        first [lr_reject_slice w off n lit 0%N 7%N scalar_lr_d_opcode
              |lr_reject_slice w off n lit 12%N 3%N scalar_lr_d_funct3
              |lr_reject_slice w off n lit 27%N 5%N scalar_lr_d_funct5
              |lr_reject_slice w off n lit 20%N 5%N scalar_lr_d_rs2]
    | |- @eq_vec 32 ?w ?lit = false =>
        apply eq_vec_false_iff;
        let H := fresh "Hword" in
        intro H; apply (f_equal (bv_extract 0 7)) in H;
        rewrite scalar_lr_d_opcode in H; apply (f_equal bv_unsigned) in H;
        vm_compute in H; discriminate H
    | |- Sail.encdec_amoop_backwards_matches (@subrange_vec_dec 32 ?w 31 27) = false =>
        lr_subrange w 31 27; rewrite scalar_lr_d_funct5; reflexivity
    | |- Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 ?w 6 0) = false =>
        rewrite (sail_low7 32), scalar_lr_d_opcode; reflexivity
    end ].

Local Opaque scalar_lr_d_word.

Local Ltac lr_skip_candidate :=
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
      refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
        ltac:(lr_reject_test)) _);
      try (etransitivity; [apply MulEquiv_DecodeFull.step_none_left |])
  end.

Local Lemma sail_lr_select_candidate {A B} (test : bool) (candidate other : ST.M A)
    (next : A -> ST.M B) :
  test = true ->
  ST.Defs.bind (if test then candidate else other) next = ST.Defs.bind candidate next.
Proof. intros ->. reflexivity. Qed.

Local Lemma lr_d_bit14 aq rl rs1 rd :
  bv_extract 14 1 (scalar_lr_d_word aq rl rs1 rd) = Z_to_bv 1 0.
Proof.
  rewrite <- (MemComposition.bv_extract_extract 2 1 12 3 32 _ ltac:(lia)).
  rewrite scalar_lr_d_funct3. apply bv_eq. reflexivity.
Qed.

Local Lemma lr_bit_matches (b : bool) :
  Sail.bool_bit_backwards_matches (Z_to_bv 1 (if b then 1 else 0)) = true.
Proof. destruct b; reflexivity. Qed.

Local Lemma lr_bit_value (b : bool) :
  Sail.bool_bit_backwards (Z_to_bv 1 (if b then 1 else 0)) = b.
Proof. destruct b; reflexivity. Qed.

Local Ltac lr_rewrite_fields :=
  cbn [Sail.encdec_reg_backwards_matches];
  repeat first
    [ rewrite (sail_low7 32), scalar_lr_d_opcode
    | progress (lr_field 31 27; rewrite scalar_lr_d_funct5)
    | progress (lr_field 24 20; rewrite scalar_lr_d_rs2)
    | progress (lr_field 19 15; rewrite scalar_lr_d_rs1)
    | progress (lr_field 14 14; rewrite lr_d_bit14)
    | progress (lr_field 13 12; rewrite scalar_lr_d_width_bits)
    | progress (lr_field 11 7; rewrite scalar_lr_d_rd)
    | progress (lr_field 26 26; rewrite scalar_lr_d_aq)
    | progress (lr_field 25 25; rewrite scalar_lr_d_rl) ];
  repeat rewrite lr_bit_matches.

Theorem sail_decode_lr_d_symbolic aq rl rs1 rd :
  Sail.ext_decode (scalar_lr_d_word aq rl rs1 rd) =
    ST.returnM (ST.LOADRES (aq, rl, ST.Regidx rs1, 8, ST.Regidx rd)).
Proof.
  unfold Sail.ext_decode, Sail.encdec_backwards; cbn beta zeta.
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
      refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
        ltac:(apply Bool.andb_false_iff; right; apply scalar_lr_d_not_zicbop)) _);
      etransitivity; [apply MulEquiv_DecodeFull.step_none_left |]
  end.
  rewrite MulEquiv_DecodeFull.skip_disabled_ntl at 1.
  etransitivity; [apply MulEquiv_DecodeFull.step_none_left |].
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
  repeat lr_skip_candidate.
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
      let H := fresh "Hlr" in
      assert (H : test = true) by (lr_rewrite_fields; reflexivity);
      refine (eq_trans (sail_lr_select_candidate test yes no k H) _);
      clear H
  end.
  lazymatch goal with
  | |- ST.Defs.bind ?body ?k = _ =>
      assert (Hpayload : body = ST.returnM
        (Some (ST.LOADRES (aq, rl, ST.Regidx rs1, 8, ST.Regidx rd)))) by
        (lr_rewrite_fields; rewrite !lr_bit_value, scalar_lr_d_zalrsc_enabled,
          scalar_lr_d_sail_width_is_8, !MulEquiv_DecodeFull.reg_decoding_id; reflexivity);
      rewrite Hpayload
  end.
  reflexivity.
Qed.

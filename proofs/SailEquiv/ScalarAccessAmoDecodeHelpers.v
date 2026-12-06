(** * Reusable proof tactics for symbolic AMO-family decoder arms *)
From Stdlib Require Import Bool ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVMProofs.SailEquiv Require Import SailBridge SailWordOps Bitfield
  MemComposition MulEquiv_DecodeFull ScalarAccessFpSignDecode.

Open Scope Z_scope.

(** Generic AMO word field normalization. Keep the decoder-specific field
    equations as arguments so LR.D and SC.D can share the same tactics. *)
Ltac amo_decode_subrange w high low :=
  let off := eval compute in (Z.to_N low) in
  let width := eval compute in (Z.to_N (high - low + 1)) in
  let H := fresh "Hamo_subrange" in
  assert (H : @subrange_vec_dec 32 w high low = bv_extract off width w)
    by (unfold subrange_vec_dec; rewrite autocast_refl; unfold to_word_idx;
        rewrite MachineWord.cast_idx_refl; reflexivity);
  rewrite H; clear H.

Ltac amo_decode_field high low :=
  match goal with
  | |- context [@subrange_vec_dec 32 ?w high low] =>
      amo_decode_subrange w high low
  end.

Ltac amo_decode_reject_slice w off n lit field len Hfield :=
  let lo := eval compute in (N.max off field) in
  let hi := eval compute in (N.min (off + n)%N (field + len)%N) in
  let count := eval compute in (hi - lo)%N in
  lazymatch count with N0 => fail 0 | _ => idtac end;
  let inner := eval compute in (lo - off)%N in
  let fixed_inner := eval compute in (lo - field)%N in
  apply (fp_decoder_slice_mismatch w off n inner count lit ltac:(lia));
  let H := fresh "Hamo_slice" in
  intro H; change (bv_extract lo count w = bv_extract inner count lit) in H;
  let Heq := fresh "Hamo_extract" in
  pose proof (MemComposition.bv_extract_extract fixed_inner count field len 32 w
    ltac:(lia)) as Heq;
  change (bv_extract fixed_inner count (bv_extract field len w) =
    bv_extract lo count w) in Heq;
  rewrite <- Heq, Hfield in H;
  apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H.

Ltac amo_decode_reject_test opcode_field funct3_field funct5_field rs2_field :=
  first
  [ solve [rewrite (sail_low7 32), opcode_field; reflexivity]
  | lazymatch goal with
    | |- (?a && ?b)%bool = false =>
        apply Bool.andb_false_iff;
        first [right; amo_decode_reject_test opcode_field funct3_field funct5_field rs2_field
              | left; amo_decode_reject_test opcode_field funct3_field funct5_field rs2_field]
    | |- (?a || ?b)%bool = false =>
        apply Bool.orb_false_iff; split;
        amo_decode_reject_test opcode_field funct3_field funct5_field rs2_field
    | |- @eq_vec ?width (@subrange_vec_dec 32 ?w ?high ?low) ?lit = false =>
        amo_decode_subrange w high low; apply eq_vec_false_iff;
        let off := eval compute in (Z.to_N low) in
        let n := eval compute in (Z.to_N (high - low + 1)) in
        change (bv_extract off n w <> lit);
        first [amo_decode_reject_slice w off n lit 0%N 7%N opcode_field
              |amo_decode_reject_slice w off n lit 12%N 3%N funct3_field
              |amo_decode_reject_slice w off n lit 27%N 5%N funct5_field
              |amo_decode_reject_slice w off n lit 20%N 5%N rs2_field]
    | |- @eq_vec 32 ?w ?lit = false =>
        apply eq_vec_false_iff;
        let H := fresh "Hamo_word" in
        intro H; apply (f_equal (bv_extract 0 7)) in H;
        rewrite opcode_field in H; apply (f_equal bv_unsigned) in H;
        vm_compute in H; discriminate H
    | |- Sail.encdec_amoop_backwards_matches (@subrange_vec_dec 32 ?w 31 27) = false =>
        amo_decode_subrange w 31 27; rewrite funct5_field; reflexivity
    | |- Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 ?w 6 0) = false =>
        rewrite (sail_low7 32), opcode_field; reflexivity
    end ].

Ltac amo_decode_skip_candidate opcode_field funct3_field funct5_field rs2_field :=
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
      refine (eq_trans
        (MulEquiv_DecodeFull.peel_false_chain test yes no k
          ltac:(amo_decode_reject_test opcode_field funct3_field funct5_field rs2_field)) _);
      try (etransitivity; [apply MulEquiv_DecodeFull.step_none_left |])
  end.

Lemma amo_decode_select_candidate {A B} (test : bool) (candidate other : ST.M A)
    (next : A -> ST.M B) :
  test = true ->
  ST.Defs.bind (if test then candidate else other) next = ST.Defs.bind candidate next.
Proof. intros ->. reflexivity. Qed.

Lemma amo_decode_bit_matches (b : bool) :
  Sail.bool_bit_backwards_matches (Z_to_bv 1 (if b then 1 else 0)) = true.
Proof. destruct b; reflexivity. Qed.

Lemma amo_decode_bit_value (b : bool) :
  Sail.bool_bit_backwards (Z_to_bv 1 (if b then 1 else 0)) = b.
Proof. destruct b; reflexivity. Qed.

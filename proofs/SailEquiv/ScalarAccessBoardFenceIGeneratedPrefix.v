(** * Symbolic prefix of the generated decoder on FENCE.I words *)
From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailWordOps
  MemComposition MulEquiv_DecodeFull ScalarAccessCsrDecodeRawPrefix.

Open Scope Z_scope.

Definition scalar_fencei_decode_fields (raw : word32) : Prop :=
  bv_extract 0 7 raw = Z_to_bv 7 0xf /\
  bv_extract 12 3 raw = Z_to_bv 3 1.

Local Ltac fencei_different_field field :=
  let H := fresh "Hdifference" in
  intro H; rewrite field in H; apply (f_equal bv_unsigned) in H;
  vm_compute in H; discriminate H.

Local Lemma scalar_fencei_not_utype raw :
  bv_extract 0 7 raw = Z_to_bv 7 0xf ->
  Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 raw 6 0) = false.
Proof. intro Hopcode. rewrite (sail_low7 32), Hopcode. reflexivity. Qed.

Local Lemma scalar_fencei_low7_mismatch (raw : word32) (literal : bv 7) :
  bv_extract 0 7 raw = Z_to_bv 7 0xf ->
  (Z_to_bv 7 0xf : bv 7) <> literal ->
  @eq_vec 7 (@subrange_vec_dec 32 raw 6 0) literal = false.
Proof.
  intros Hopcode Hliteral. apply eq_vec_false_iff.
  rewrite (sail_low7 32).
  change (bv_extract 0 7 raw <> literal). now rewrite Hopcode.
Qed.

Local Lemma scalar_fencei_low20_mismatch (raw : word32) (literal : bv 20) :
  bv_extract 0 7 raw <> bv_extract 0 7 literal ->
  @eq_vec 20 (@subrange_vec_dec 32 raw 19 0) literal = false.
Proof.
  intro Hfield. apply eq_vec_false_iff. rewrite (sail_low20 32).
  intro Hslice. apply Hfield.
  pose proof (MemComposition.bv_extract_extract 0 7 0 20 32 raw ltac:(lia)) as Hextract.
  change (bv_extract 0 7 (bv_extract 0 20 raw) = bv_extract 0 7 raw) in Hextract.
  exact (eq_trans (eq_sym Hextract) (f_equal (bv_extract 0 7) Hslice)).
Qed.

Local Lemma scalar_fencei_full_word_mismatch (raw literal : word32) off len :
  bv_extract off len literal <> bv_extract off len raw ->
  @eq_vec 32 raw literal = false.
Proof. intros Hfield. apply eq_vec_false_iff. intros ->. contradiction. Qed.

Local Lemma scalar_fencei_skip_svinval {A} (test : bool) (run : bool -> ST.M A) :
  test = false ->
  ST.Defs.bind (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Svinval) (ST.returnM test)) run = run false.
Proof. intros ->. reflexivity. Qed.

Ltac scalar_fencei_reject_guard raw opcode funct :=
  first [solve [rewrite (scalar_fencei_not_utype raw opcode); rewrite ?Bool.andb_false_r; reflexivity]
        | solve [rewrite (sail_low7 32), opcode, ?MulEquiv_DecodeFull.reg_decoding_matches;
            rewrite ?Bool.andb_false_r; reflexivity]
        | lazymatch goal with
          | |- (?a && ?b)%bool = false => apply andb_false_iff;
              first [right; scalar_fencei_reject_guard raw opcode funct
                    | left; scalar_fencei_reject_guard raw opcode funct]
          | |- (?a || ?b)%bool = false => apply orb_false_iff; split;
              scalar_fencei_reject_guard raw opcode funct
          | |- @eq_vec ?width (@subrange_vec_dec 32 raw 6 0) ?literal = false =>
              apply (scalar_fencei_low7_mismatch raw literal opcode);
              let H := fresh "Hopcode_mismatch" in
              intro H; apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H
          | |- Sail.encdec_uop_backwards_matches _ = false =>
              exact (scalar_fencei_not_utype raw opcode)
          | |- @eq_vec ?width (@subrange_vec_dec 32 raw 19 0) ?literal = false =>
              apply (scalar_fencei_low20_mismatch raw literal);
              fencei_different_field opcode
          | |- @eq_vec ?width (@subrange_vec_dec 32 raw 14 0) ?literal = false =>
              first [
                apply (ScalarAccessCsrDecodeRawPrefix.csr_raw_low15_field raw literal 0%N 7%N ltac:(lia));
                fencei_different_field opcode
              | apply (ScalarAccessCsrDecodeRawPrefix.csr_raw_low15_field raw literal 12%N 3%N ltac:(lia));
                fencei_different_field funct]
          | |- @eq_vec ?width (@subrange_vec_dec 32 raw 14 12) ?literal = false =>
              apply eq_vec_false_iff; rewrite sail_slice_funct3;
              change (bv_extract 12 3 raw <> literal); fencei_different_field funct
          | |- @eq_vec ?width ?word ?literal = false =>
              constr_eq word raw;
              first [
                apply (scalar_fencei_full_word_mismatch raw literal 0%N 7%N);
                rewrite opcode;
                let H := fresh "Hopcode_mismatch" in intro H;
                apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H
              | apply (scalar_fencei_full_word_mismatch raw literal 12%N 3%N);
                rewrite funct;
                let H := fresh "Hfunct_mismatch" in intro H;
                apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H]
          | |- _ => reflexivity
          end].

Ltac scalar_fencei_decoder_peel raw opcode funct :=
  first [
    lazymatch goal with
    | |- ST.Defs.bind (if ?test then ?yes else ST.returnM None)
        (fun w => match w with Some v => ST.returnM v | None => ?rest end) = _ =>
        refine (eq_trans (ScalarAccessCsrDecodeRawPrefix.csr_reject_option test yes rest
          ltac:(scalar_fencei_reject_guard raw opcode funct)) _)
    end
  | lazymatch goal with
    | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
        refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
          ltac:(scalar_fencei_reject_guard raw opcode funct)) _);
        try (etransitivity; [apply MulEquiv_DecodeFull.step_none_left|])
    end
  | lazymatch goal with
    | |- ST.Defs.bind
        (ST.Defs.bind (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Svinval)
          (ST.returnM ?test)) ?branch) ?k = _ =>
        refine (eq_trans (f_equal (fun decoded => ST.Defs.bind decoded k)
          (scalar_fencei_skip_svinval test branch
            ltac:(scalar_fencei_reject_guard raw opcode funct))) _);
        cbn beta iota zeta
    end
  | lazymatch goal with
    | |- ST.Defs.bind (if ?guard then _ else _) _ = _ =>
        idtac "unmatched FENCE.I guard" guard; fail 1
    | |- ?head _ _ = _ =>
        idtac "unmatched FENCE.I decoder head" head; fail 1
    end].

Local Ltac scalar_fencei_decoder_skip_pause :=
  lazymatch goal with
  | |- ST.Defs.bind
        (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Zihintpause) (ST.returnM ?pause))
        (fun w => ST.Defs.bind
           (if w then _ else
              ST.Defs.bind
                (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Zicfilp) (ST.returnM ?lp))
                (fun w' => if w' then _ else _))
           ?k) = _ =>
      refine (eq_trans (MulEquiv_DecodeFull.skip_pause_lp pause lp _ _ _ k) _)
  end.

Definition scalar_fencei_decoder_prefix_4 (raw : word32) (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (destruct fields as [opcode funct];
    unfold Sail.ext_decode, Sail.encdec_backwards; cbn beta zeta;
    scalar_fencei_decoder_peel raw opcode funct;
    rewrite MulEquiv_DecodeFull.skip_disabled_ntl at 1;
    (etransitivity; [apply MulEquiv_DecodeFull.step_none_left|]);
    scalar_fencei_decoder_skip_pause; cbn beta iota zeta;
    do 4 (scalar_fencei_decoder_peel raw opcode funct);
    reflexivity).
Defined.

Definition scalar_fencei_decoder_prefix_16 (raw : word32) (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fencei_decoder_prefix_4 raw fields;
    destruct fields as [opcode funct];
    do 12 (scalar_fencei_decoder_peel raw opcode funct);
    reflexivity).
Defined.

Definition scalar_fencei_decoder_prefix_32 (raw : word32) (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fencei_decoder_prefix_16 raw fields;
    destruct fields as [opcode funct];
    do 16 (scalar_fencei_decoder_peel raw opcode funct);
    reflexivity).
Defined.

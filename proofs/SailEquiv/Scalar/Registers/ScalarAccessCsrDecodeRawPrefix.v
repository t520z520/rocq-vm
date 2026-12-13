(** * Symbolic prefix of the generated base decoder on CSR words *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailWordOps Bitfield CsrComposition MulEquiv_DecodeFull MemComposition.

Open Scope Z_scope.

Definition scalar_csr_raw_fields (raw : word32) : Prop :=
  bv_extract 0 7 raw = Z_to_bv 7 0x73 /\
  bv_extract 12 3 raw <> Z_to_bv 3 0 /\ bv_extract 12 3 raw <> Z_to_bv 3 4.

Lemma scalar_csr_encoding_fields csr src rd imm op :
  scalar_csr_raw_fields (encode_csr_raw csr src rd imm op).
Proof.
  unfold scalar_csr_raw_fields. rewrite encode_csr_opcode, encode_csr_funct3.
  destruct imm, op; repeat split; try reflexivity;
    intro H; apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H.
Qed.

Local Lemma csr_raw_low15_field  (raw : word32) (literal : bv 15) off len :
  (off + len <= 15)%N ->
  bv_extract off len raw <> bv_extract off len literal ->
  @eq_vec 15 (@subrange_vec_dec 32 raw 14 0) literal = false.
Proof.
  intros Hfit Hfield. apply eq_vec_false_iff. rewrite (sail_low15 32). intro Hlow.
  apply Hfield.
  pose proof (MemComposition.bv_extract_extract off len 0 15 32 raw Hfit) as Hslice.
  change (bv_extract off len (bv_extract 0 15 raw) = bv_extract off len raw) in Hslice.
  change (bv_extract 0 15 raw = literal) in Hlow.
  exact (eq_trans (eq_sym Hslice) (f_equal (bv_extract off len) Hlow)).
Qed.

Local Lemma csr_raw_opcode_diff (raw : word32) (literal : bv 7) :
  bv_extract 0 7 raw = Z_to_bv 7 0x73 ->
  (Z_to_bv 7 0x73 : bv 7) <> literal ->
  @eq_vec 7 (@subrange_vec_dec 32 raw 6 0) literal = false.
Proof.
  intros Hopcode Hdiff. apply eq_vec_false_iff. rewrite (sail_low7 32).
  change (bv_extract 0 7 raw <> literal). now rewrite Hopcode.
Qed.

Local Lemma csr_raw_word_opcode_diff (raw literal : word32) :
  bv_extract 0 7 raw = Z_to_bv 7 0x73 ->
  bv_extract 0 7 literal <> Z_to_bv 7 0x73 ->
  @eq_vec 32 raw literal = false.
Proof. intros Hopcode Hdiff. apply eq_vec_false_iff. intros ->. contradiction. Qed.

Local Lemma csr_raw_word_funct_diff (raw literal : word32) (code : bv 3) :
  bv_extract 12 3 raw <> code -> bv_extract 12 3 literal = code ->
  @eq_vec 32 raw literal = false.
Proof. intros Hfunct Hcode. apply eq_vec_false_iff. intros ->. contradiction. Qed.

Local Lemma csr_raw_not_utype raw :
  bv_extract 0 7 raw = Z_to_bv 7 0x73 ->
  Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 raw 6 0) = false.
Proof. intro H. rewrite (sail_low7 32), H. reflexivity. Qed.

Local Ltac csr_decoder_contradiction Hopcode Hfunct_zero Hfunct_four :=
  let H := fresh "Hfield" in
  intro H;
  first [rewrite Hopcode in H; apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H
        | apply Hfunct_zero; exact H | apply Hfunct_four; exact H].

Local Ltac csr_decoder_false raw Hopcode Hfunct_zero Hfunct_four :=
  first [solve [rewrite (sail_low7 32), Hopcode; rewrite ?Bool.andb_false_r; reflexivity]
        | lazymatch goal with
          | |- (?a && ?b)%bool = false => apply andb_false_iff;
              first [right; csr_decoder_false raw Hopcode Hfunct_zero Hfunct_four
                    | left; csr_decoder_false raw Hopcode Hfunct_zero Hfunct_four]
          | |- (?a || ?b)%bool = false => apply orb_false_iff; split;
              csr_decoder_false raw Hopcode Hfunct_zero Hfunct_four
          | |- @eq_vec ?width (@subrange_vec_dec 32 raw 6 0) ?literal = false =>
              apply (csr_raw_opcode_diff raw literal Hopcode);
              let H := fresh "Hopcode_diff" in
              intro H; apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H
          | |- @eq_vec ?width (@subrange_vec_dec 32 raw 14 0) ?literal = false =>
              first [apply (csr_raw_low15_field raw literal 0%N 7%N ltac:(lia));
                       csr_decoder_contradiction Hopcode Hfunct_zero Hfunct_four
                    | apply (csr_raw_low15_field raw literal 12%N 3%N ltac:(lia));
                       csr_decoder_contradiction Hopcode Hfunct_zero Hfunct_four]
          | |- @eq_vec ?width (@subrange_vec_dec 32 raw 14 12) ?literal = false =>
              apply eq_vec_false_iff; rewrite sail_slice_funct3;
              csr_decoder_contradiction Hopcode Hfunct_zero Hfunct_four
          | |- @eq_vec ?width ?word ?literal = false =>
              constr_eq word raw;
              first [apply (csr_raw_word_opcode_diff raw literal Hopcode);
                       let H := fresh "Hword" in intro H;
                       apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H
                    | apply (csr_raw_word_funct_diff raw literal _ Hfunct_zero); vm_compute; reflexivity
                    | apply (csr_raw_word_funct_diff raw literal _ Hfunct_four); vm_compute; reflexivity]
          | |- Sail.encdec_uop_backwards_matches _ = false => exact (csr_raw_not_utype raw Hopcode)
          | |- _ => reflexivity
          end ].
Local Lemma csr_reject_option {A} (test : bool) (candidate : ST.M (option A))
    (rest : ST.M A) :
  test = false ->
  ST.Defs.bind (if test then candidate else ST.returnM None)
    (fun decoded => match decoded with Some value => ST.returnM value | None => rest end) = rest.
Proof. intros ->. reflexivity. Qed.

Local Ltac csr_decoder_peel raw Hopcode Hfunct_zero Hfunct_four :=
  first [lazymatch goal with
         | |- ST.Defs.bind (if ?test then ?yes else ST.returnM None)
                (fun w => match w with Some v => ST.returnM v | None => ?rest end) = _ =>
             refine (eq_trans (csr_reject_option test yes rest
               ltac:(csr_decoder_false raw Hopcode Hfunct_zero Hfunct_four)) _)
         end
        | lazymatch goal with
          | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
              refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
                ltac:(csr_decoder_false raw Hopcode Hfunct_zero Hfunct_four)) _);
              try (etransitivity; [apply MulEquiv_DecodeFull.step_none_left |])
          end
        ].

Local Ltac csr_decoder_skip_pause :=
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

Definition scalar_csr_raw_decoder_prefix_4 (raw : word32) (Hword : scalar_csr_raw_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (destruct Hword as (Hopcode & Hfunct_zero & Hfunct_four);
    unfold Sail.ext_decode, Sail.encdec_backwards; cbn beta zeta;
    csr_decoder_peel raw Hopcode Hfunct_zero Hfunct_four;
    rewrite MulEquiv_DecodeFull.skip_disabled_ntl at 1;
    (etransitivity; [apply MulEquiv_DecodeFull.step_none_left |]);
    csr_decoder_skip_pause;
    do 4 (csr_decoder_peel raw Hopcode Hfunct_zero Hfunct_four);
    reflexivity).
Defined.

Ltac scalar_csr_decoder_resume prefix raw Hword :=
  refine (eq_trans (proj2_sig (prefix raw Hword)) _);
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta [prefix proj1_sig] in left in
      change (residual = right)
  end.

Ltac scalar_csr_decoder_peel raw Hopcode Hfunct_zero Hfunct_four :=
  csr_decoder_peel raw Hopcode Hfunct_zero Hfunct_four.

Definition scalar_csr_raw_decoder_prefix_16 (raw : word32) (Hword : scalar_csr_raw_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_csr_raw_decoder_prefix_4 raw Hword;
    destruct Hword as (Hopcode & Hfunct_zero & Hfunct_four);
    do 12 (scalar_csr_decoder_peel raw Hopcode Hfunct_zero Hfunct_four);
    reflexivity).
Defined.

Definition scalar_csr_raw_decoder_prefix_32 (raw : word32) (Hword : scalar_csr_raw_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_csr_raw_decoder_prefix_16 raw Hword;
    destruct Hword as (Hopcode & Hfunct_zero & Hfunct_four);
    do 16 (scalar_csr_decoder_peel raw Hopcode Hfunct_zero Hfunct_four);
    reflexivity).
Defined.

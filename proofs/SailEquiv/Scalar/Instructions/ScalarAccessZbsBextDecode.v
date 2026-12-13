(** * Raw-word source and generated Sail decoding of Zbs BEXT *)
From Stdlib Require Import Bool ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailWordOps
  MulEquiv_DecodeFull MemComposition.

Open Scope Z_scope.

Definition scalar_zbs_register_op (b : ST.brop_zbs) : BitmanipBinOp :=
  match b with
  | ST.BCLR => BmBCLR
  | ST.BEXT => BmBEXT
  | ST.BINV => BmBINV
  | ST.BSET => BmBSET
  end.

Definition scalar_zbs_register_funct7 (b : ST.brop_zbs) : bv 7 :=
  Z_to_bv 7 (match b with
  | ST.BCLR | ST.BEXT => 0x24
  | ST.BINV => 0x34
  | ST.BSET => 0x14
  end).

Definition scalar_zbs_register_funct3 (b : ST.brop_zbs) : bv 3 :=
  Z_to_bv 3 (match b with ST.BEXT => 5 | _ => 1 end).

Definition scalar_zbs_register_word (raw : word32) (b : ST.brop_zbs) : Prop :=
  bv_extract 0 7 raw = Z_to_bv 7 0x33 /\
  bv_extract 25 7 raw = scalar_zbs_register_funct7 b /\
  bv_extract 12 3 raw = scalar_zbs_register_funct3 b.

Definition scalar_zbs_register_source (raw : word32) b :=
  I_Bitmanip (scalar_zbs_register_op b)
    (bv_extract 7 5 raw) (bv_extract 15 5 raw) (bv_extract 20 5 raw).

Definition scalar_zbs_register_target (raw : word32) b :=
  ST.ZBS_RTYPE (ST.Regidx (bv_extract 20 5 raw), ST.Regidx (bv_extract 15 5 raw),
    ST.Regidx (bv_extract 7 5 raw), b).

Lemma scalar_zbs_register_source_decode raw b :
  scalar_zbs_register_word raw b ->
  decode32 raw = Some (scalar_zbs_register_source raw b).
Proof.
  intros (Hopcode & Hfunct7 & Hfunct3). unfold decode32; cbn beta zeta.
  rewrite Hopcode. change (bv_unsigned (Z_to_bv 7 0x33)) with 0x33.
  cbn beta iota zeta. rewrite Hfunct7, Hfunct3.
  destruct b; reflexivity.
Qed.

Local Lemma zbs_decoder_slice_mismatch (w : word32) (off width shift len : N)
    (literal : bv width) :
  (shift + len <= width)%N ->
  bv_extract (off + shift) len w <> bv_extract shift len literal ->
  bv_extract off width w <> literal.
Proof.
  intros Hbounds Hdiff Heq. apply Hdiff.
  now rewrite <- (MemComposition.bv_extract_extract shift len off width 32 w Hbounds), Heq.
Qed.

Local Ltac zbs_disjoint word off width lit field fieldwidth field_eq :=
  let lo := eval compute in (N.max off field) in
  let hi := eval compute in (N.min (off + width)%N (field + fieldwidth)%N) in
  let len := eval compute in (hi - lo)%N in
  lazymatch len with N0 => fail 0 | _ => idtac end;
  let shift := eval compute in (lo - off)%N in
  let field_shift := eval compute in (lo - field)%N in
  apply (zbs_decoder_slice_mismatch word off width shift len lit ltac:(lia));
  let H := fresh "Hcandidate" in
  intro H;
  change (bv_extract lo len word = bv_extract shift len lit) in H;
  let Hfield := fresh "Hfield" in
  pose proof (MemComposition.bv_extract_extract field_shift len field fieldwidth 32 word
    ltac:(lia)) as Hfield;
  change (bv_extract field_shift len (bv_extract field fieldwidth word) =
    bv_extract lo len word) in Hfield;
  rewrite <- Hfield, field_eq in H;
  apply (f_equal bv_unsigned) in H;
  vm_compute in H; discriminate H.

Local Lemma zbs_register_not_utype raw :
  bv_extract 0 7 raw = Z_to_bv 7 0x33 ->
  Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 raw 6 0) = false.
Proof. intros Hopcode. rewrite (sail_low7 32), Hopcode. vm_compute. reflexivity. Qed.

Local Lemma zbs_register_not_literal (raw literal : word32) :
  bv_extract 0 7 raw = Z_to_bv 7 0x33 ->
  bv_extract 0 7 literal <> Z_to_bv 7 0x33 ->
  @eq_vec 32 raw literal = false.
Proof.
  intros Hopcode Hliteral. apply eq_vec_false_iff.
  intros ->. contradiction.
Qed.

Local Ltac zbs_false_test opcode funct7 funct3 :=
  first
  [ solve [rewrite (sail_low7 32), opcode;
      first [reflexivity | rewrite Bool.andb_false_r; reflexivity]]
  | lazymatch goal with
    | |- (?a && ?b)%bool = false =>
        apply Bool.andb_false_iff;
        first [right; zbs_false_test opcode funct7 funct3
              | left; zbs_false_test opcode funct7 funct3]
    | |- (?a || ?b)%bool = false =>
        apply Bool.orb_false_iff; split; zbs_false_test opcode funct7 funct3
    | |- @eq_vec ?width (@subrange_vec_dec 32 ?word ?high ?low) ?lit = false =>
        first [rewrite sail_slice_funct7, funct7; reflexivity
              | rewrite sail_slice_funct3, funct3; reflexivity
              | apply eq_vec_false_iff;
                let off := eval compute in (Z.to_N low) in
                let n := eval compute in (Z.to_N (high - low + 1)) in
                let Hslice := fresh "Hslice" in
                assert (Hslice : @subrange_vec_dec 32 word high low = bv_extract off n word)
                  by (unfold subrange_vec_dec; rewrite autocast_refl; unfold to_word_idx;
                    rewrite MachineWord.cast_idx_refl; reflexivity);
                rewrite Hslice;
                first [zbs_disjoint word off n lit 0%N 7%N opcode
                      | zbs_disjoint word off n lit 25%N 7%N funct7
                      | zbs_disjoint word off n lit 12%N 3%N funct3]]
    | |- @eq_vec ?width ?word ?lit = false =>
        refine (zbs_register_not_literal word lit opcode _);
        let H := fresh "Hliteral" in intro H;
        apply (f_equal bv_unsigned) in H;
        vm_compute in H; discriminate H
    | |- Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 ?word 6 0) = false =>
        exact (zbs_register_not_utype word opcode)
    | |- _ => first [rewrite (sail_low7 32), opcode; reflexivity | reflexivity]
    end ].

Local Lemma zbs_reject_candidate {A} (test : bool) (candidate : ST.M (option A))
    (rest : ST.M A) :
  test = false ->
  ST.Defs.bind (if test then candidate else ST.returnM None)
    (fun decoded => match decoded with Some value => ST.returnM value | None => rest end) = rest.
Proof. intros ->. reflexivity. Qed.

Local Ltac zbs_peel_false opcode funct7 funct3 :=
  first
  [ lazymatch goal with
    | |- ST.Defs.bind (if ?test then ?yes else ST.returnM None)
          (fun w => match w with Some v => ST.returnM v | None => ?rest end) = _ =>
        refine (eq_trans (zbs_reject_candidate test yes rest
          ltac:(zbs_false_test opcode funct7 funct3)) _)
    end
  | lazymatch goal with
    | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
        refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
          ltac:(zbs_false_test opcode funct7 funct3)) _);
        try (etransitivity; [apply MulEquiv_DecodeFull.step_none_left |])
    end ].

Local Ltac zbs_skip_pause_lp :=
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

Local Lemma zbs_currently_enabled :
  Sail.currentlyEnabled ST.Ext_Zbs = ST.returnM true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma zbs_select_candidate {A B} (test : bool) (candidate other : ST.M A)
    (next : A -> ST.M B) :
  test = true ->
  ST.Defs.bind (if test then candidate else other) next = ST.Defs.bind candidate next.
Proof. intros ->. reflexivity. Qed.

Local Lemma zbs_bext_candidate_matches (raw : word32) :
  scalar_zbs_register_word raw ST.BEXT ->
  ((Sail.encdec_reg_backwards_matches (@subrange_vec_dec 32 raw 24 20) &&
    (Sail.encdec_reg_backwards_matches (@subrange_vec_dec 32 raw 19 15) &&
     Sail.encdec_reg_backwards_matches (@subrange_vec_dec 32 raw 11 7))) &&
   (eq_vec (@subrange_vec_dec 32 raw 31 25) (Z_to_bv 7 0x24) &&
    (eq_vec (@subrange_vec_dec 32 raw 14 12) (Z_to_bv 3 5) &&
     eq_vec (@subrange_vec_dec 32 raw 6 0) (Z_to_bv 7 0x33))))%bool = true.
Proof.
  intros (Hopcode & Hfunct7 & Hfunct3).
  rewrite !MulEquiv_DecodeFull.reg_decoding_matches.
  rewrite (sail_slice_funct7 raw), (sail_slice_funct3 raw), (sail_low7 32 raw).
  change ((@eq_vec 7 (bv_extract 25 7 raw) (Z_to_bv 7 0x24) &&
    (@eq_vec 3 (bv_extract 12 3 raw) (Z_to_bv 3 5) &&
      @eq_vec 7 (bv_extract 0 7 raw) (Z_to_bv 7 0x33)))%bool = true).
  rewrite Hfunct7, Hfunct3, Hopcode. reflexivity.
Qed.

(** Keep the rejected alternatives in separate opaque proofs. The transparent
    projections expose only the residual decoder to the following proof. *)
Local Ltac zbs_resume prefix raw Hword :=
  refine (eq_trans (proj2_sig (prefix raw Hword)) _);
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta [prefix proj1_sig] in left in
      change (residual = right)
  end.

Local Ltac zbs_peel_bext Hword :=
  let Hopcode := fresh "Hopcode" in
  let Hfunct7 := fresh "Hfunct7" in
  let Hfunct3 := fresh "Hfunct3" in
  destruct Hword as (Hopcode & Hfunct7 & Hfunct3);
  cbn [scalar_zbs_register_funct7 scalar_zbs_register_funct3] in Hfunct7, Hfunct3;
  do 16 (zbs_peel_false Hopcode Hfunct7 Hfunct3).

Local Definition zbs_bext_prefix_16 raw
    (Hword : scalar_zbs_register_word raw ST.BEXT) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (pose proof Hword as (Hopcode & Hfunct7 & Hfunct3);
    unfold Sail.ext_decode, Sail.encdec_backwards; cbn beta zeta;
    zbs_peel_false Hopcode Hfunct7 Hfunct3;
    rewrite MulEquiv_DecodeFull.skip_disabled_ntl at 1;
    (etransitivity; [apply MulEquiv_DecodeFull.step_none_left |]);
    zbs_skip_pause_lp;
    zbs_peel_bext Hword;
    reflexivity).
Defined.

Local Definition zbs_bext_prefix_32 raw
    (Hword : scalar_zbs_register_word raw ST.BEXT) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (zbs_resume zbs_bext_prefix_16 raw Hword;
    zbs_peel_bext Hword; reflexivity).
Defined.

Local Definition zbs_bext_prefix_48 raw
    (Hword : scalar_zbs_register_word raw ST.BEXT) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (zbs_resume zbs_bext_prefix_32 raw Hword;
    zbs_peel_bext Hword; reflexivity).
Defined.

Local Definition zbs_bext_prefix_64 raw
    (Hword : scalar_zbs_register_word raw ST.BEXT) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (zbs_resume zbs_bext_prefix_48 raw Hword;
    zbs_peel_bext Hword; reflexivity).
Defined.

Lemma scalar_zbs_register_sail_decode_bext raw :
  scalar_zbs_register_word raw ST.BEXT ->
  Sail.ext_decode raw = ST.returnM (scalar_zbs_register_target raw ST.BEXT).
Proof.
  intros Hword. pose proof (zbs_bext_candidate_matches raw Hword) as Hmatch.
  zbs_resume zbs_bext_prefix_64 raw Hword.
  destruct Hword as (Hopcode & Hfunct7 & Hfunct3).
  cbn [scalar_zbs_register_funct7 scalar_zbs_register_funct3] in Hfunct7, Hfunct3.
  repeat (zbs_peel_false Hopcode Hfunct7 Hfunct3).
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
      refine (eq_trans (zbs_select_candidate test yes no k Hmatch) _)
  end.
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = ST.returnM ?ins =>
      let H := fresh "Hdecoded" in
      assert (H : body = ST.returnM (Some ins))
        by (rewrite sail_slice_rs2, sail_slice_rs1, sail_slice_rd,
          !MulEquiv_DecodeFull.reg_decoding_id, zbs_currently_enabled; reflexivity);
      now rewrite H at 1
  end.
Qed.

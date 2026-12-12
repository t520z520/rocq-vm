(** * Symbolic prefix of the generated decoder on FENCE words *)
From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailWordOps
  Bitfield MemComposition MulEquiv_DecodeFull ScalarAccessCsrDecodeRawPrefix
  ScalarAccessBoardFenceModesDecode.
From RocqVM.ISA Require Import Ast Decode.

Open Scope Z_scope.

Definition scalar_fence_modes_fields_word
    (mode pred succ : bv 4) (rs rd : bv 5) : word32 :=
  Z_to_bv 32 (0x0f + 2^28 * bv_unsigned mode + 2^24 * bv_unsigned pred +
    2^20 * bv_unsigned succ + 2^15 * bv_unsigned rs + 2^7 * bv_unsigned rd).

Definition scalar_fence_modes_fields_source
    (mode pred succ : bv 4) (_rs _rd : bv 5) : Instr :=
  I_Fence mode pred succ.

Definition scalar_fence_modes_fields_sail
    (mode pred succ : bv 4) (rs rd : bv 5) : ST.instruction :=
  if bool_decide
      (mode = Z_to_bv 4 8 /\ pred = Z_to_bv 4 3 /\ succ = Z_to_bv 4 3 /\
       rs = Z_to_bv 5 0 /\ rd = Z_to_bv 5 0)
  then ST.FENCE_TSO tt
  else ST.FENCE (mode, pred, succ, ST.Regidx rs, ST.Regidx rd).

Definition scalar_fence_modes_fields_packed
    (mode pred succ : bv 4) (rs rd : bv 5) : word32 :=
  bv_concat 32 mode
    (bv_concat 28 pred
      (bv_concat 24 succ
        (bv_concat 20 rs
          (bv_concat 15 (Z_to_bv 3 0)
            (bv_concat 12 rd (Z_to_bv 7 0x0f)))))).

Lemma scalar_fence_modes_fields_word_packed mode pred succ rs rd :
  scalar_fence_modes_fields_word mode pred succ rs rd =
    scalar_fence_modes_fields_packed mode pred succ rs rd.
Proof.
  unfold scalar_fence_modes_fields_word.
  replace (0x0f + 2 ^ 28 * bv_unsigned mode + 2 ^ 24 * bv_unsigned pred +
      2 ^ 20 * bv_unsigned succ + 2 ^ 15 * bv_unsigned rs + 2 ^ 7 * bv_unsigned rd)
    with (bv_unsigned (scalar_fence_modes_fields_packed mode pred succ rs rd)).
  - apply Z_to_bv_bv_unsigned.
  - unfold scalar_fence_modes_fields_packed.
    rewrite (concat_unsigned_add 4 28), (concat_unsigned_add 4 24),
      (concat_unsigned_add 4 20), (concat_unsigned_add 5 15),
      (concat_unsigned_add 3 12), (concat_unsigned_add 5 7).
    change (bv_unsigned mode * 2 ^ 28 + (bv_unsigned pred * 2 ^ 24 +
      (bv_unsigned succ * 2 ^ 20 + (bv_unsigned rs * 2 ^ 15 +
      (0 * 2 ^ 12 + (bv_unsigned rd * 2 ^ 7 + 15))))) =
      15 + 2 ^ 28 * bv_unsigned mode + 2 ^ 24 * bv_unsigned pred +
      2 ^ 20 * bv_unsigned succ + 2 ^ 15 * bv_unsigned rs + 2 ^ 7 * bv_unsigned rd).
    lia.
Qed.

Lemma scalar_fence_modes_fields_projections mode pred succ rs rd :
  let word := scalar_fence_modes_fields_word mode pred succ rs rd in
  bv_extract 0 7 word = Z_to_bv 7 0x0f /\
  bv_extract 7 5 word = rd /\
  bv_extract 12 3 word = Z_to_bv 3 0 /\
  bv_extract 15 5 word = rs /\
  bv_extract 20 4 word = succ /\
  bv_extract 24 4 word = pred /\
  bv_extract 28 4 word = mode.
Proof.
  cbv zeta. rewrite scalar_fence_modes_fields_word_packed.
  unfold scalar_fence_modes_fields_packed. repeat split.
  - rewrite (extract_concat_low 4 28), (extract_concat_low 4 24),
      (extract_concat_low 4 20), (extract_concat_low 5 15),
      (extract_concat_low 3 12), (extract_concat_low 5 7) by lia.
    apply extract_all.
  - rewrite (extract_concat_low 4 28), (extract_concat_low 4 24),
      (extract_concat_low 4 20), (extract_concat_low 5 15),
      (extract_concat_low 3 12) by lia.
    rewrite (extract_concat_high 5 7). apply extract_all.
  - rewrite (extract_concat_low 4 28), (extract_concat_low 4 24),
      (extract_concat_low 4 20), (extract_concat_low 5 15) by lia.
    rewrite (extract_concat_high 3 12). apply extract_all.
  - rewrite (extract_concat_low 4 28), (extract_concat_low 4 24),
      (extract_concat_low 4 20) by lia.
    rewrite (extract_concat_high 5 15). apply extract_all.
  - rewrite (extract_concat_low 4 28), (extract_concat_low 4 24) by lia.
    rewrite (extract_concat_high 4 20). apply extract_all.
  - rewrite (extract_concat_low 4 28) by lia.
    rewrite (extract_concat_high 4 24). apply extract_all.
  - rewrite (extract_concat_high 4 28). apply extract_all.
Qed.

Theorem scalar_fence_modes_fields_source_decode mode pred succ rs rd :
  decode32 (scalar_fence_modes_fields_word mode pred succ rs rd) =
    Some (scalar_fence_modes_fields_source mode pred succ rs rd).
Proof.
  destruct (scalar_fence_modes_fields_projections mode pred succ rs rd)
    as (Hopcode & Hrd & Hfunct & Hrs & Hsucc & Hpred & Hmode).
  unfold decode32. cbn beta zeta.
  rewrite Hopcode, Hfunct, Hrd, Hrs, Hsucc, Hpred, Hmode. reflexivity.
Qed.

Definition scalar_fence_decode_fields (raw : word32) : Prop :=
  bv_extract 0 7 raw = Z_to_bv 7 0xf /\
  bv_extract 12 3 raw = Z_to_bv 3 0.

Local Lemma scalar_fence_slice_mode (x : mword 32) :
  subrange_vec_dec x 31 28 = bv_extract 28 4 x.
Proof. unfold subrange_vec_dec. rewrite autocast_refl. unfold to_word_idx.
  rewrite MachineWord.cast_idx_refl. reflexivity. Qed.

Local Lemma scalar_fence_slice_pred (x : mword 32) :
  subrange_vec_dec x 27 24 = bv_extract 24 4 x.
Proof. unfold subrange_vec_dec. rewrite autocast_refl. unfold to_word_idx.
  rewrite MachineWord.cast_idx_refl. reflexivity. Qed.

Local Lemma scalar_fence_slice_succ (x : mword 32) :
  subrange_vec_dec x 23 20 = bv_extract 20 4 x.
Proof. unfold subrange_vec_dec. rewrite autocast_refl. unfold to_word_idx.
  rewrite MachineWord.cast_idx_refl. reflexivity. Qed.

Local Ltac fence_different_field field :=
  let H := fresh "Hdifference" in
  intro H; rewrite field in H; apply (f_equal bv_unsigned) in H;
  vm_compute in H; discriminate H.

Local Lemma scalar_fence_not_utype raw :
  bv_extract 0 7 raw = Z_to_bv 7 0xf ->
  Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 raw 6 0) = false.
Proof. intro Hopcode. rewrite (sail_low7 32), Hopcode. reflexivity. Qed.

Local Lemma scalar_fence_low7_mismatch (raw : word32) (literal : bv 7) :
  bv_extract 0 7 raw = Z_to_bv 7 0xf ->
  (Z_to_bv 7 0xf : bv 7) <> literal ->
  @eq_vec 7 (@subrange_vec_dec 32 raw 6 0) literal = false.
Proof.
  intros Hopcode Hliteral. apply eq_vec_false_iff.
  rewrite (sail_low7 32).
  change (bv_extract 0 7 raw <> literal). now rewrite Hopcode.
Qed.

Local Lemma scalar_fence_low20_mismatch (raw : word32) (literal : bv 20) :
  bv_extract 0 7 raw <> bv_extract 0 7 literal ->
  @eq_vec 20 (@subrange_vec_dec 32 raw 19 0) literal = false.
Proof.
  intro Hfield. apply eq_vec_false_iff. rewrite (sail_low20 32).
  intro Hslice. apply Hfield.
  pose proof (MemComposition.bv_extract_extract 0 7 0 20 32 raw ltac:(lia)) as Hextract.
  change (bv_extract 0 7 (bv_extract 0 20 raw) = bv_extract 0 7 raw) in Hextract.
  exact (eq_trans (eq_sym Hextract) (f_equal (bv_extract 0 7) Hslice)).
Qed.

Local Lemma scalar_fence_full_word_mismatch (raw literal : word32) off len :
  bv_extract off len literal <> bv_extract off len raw ->
  @eq_vec 32 raw literal = false.
Proof. intros Hfield. apply eq_vec_false_iff. intros ->. contradiction. Qed.

Local Lemma scalar_fence_skip_svinval {A} (test : bool) (run : bool -> ST.M A) :
  test = false ->
  ST.Defs.bind (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Svinval) (ST.returnM test)) run = run false.
Proof. intros ->. reflexivity. Qed.

Ltac scalar_fence_reject_guard raw opcode funct :=
  first [solve [rewrite (scalar_fence_not_utype raw opcode); rewrite ?Bool.andb_false_r; reflexivity]
        | solve [rewrite (sail_low7 32), opcode, ?MulEquiv_DecodeFull.reg_decoding_matches;
            rewrite ?Bool.andb_false_r; reflexivity]
        | lazymatch goal with
          | |- (?a && ?b)%bool = false => apply andb_false_iff;
              first [right; scalar_fence_reject_guard raw opcode funct
                    | left; scalar_fence_reject_guard raw opcode funct]
          | |- (?a || ?b)%bool = false => apply orb_false_iff; split;
              scalar_fence_reject_guard raw opcode funct
          | |- @eq_vec ?width (@subrange_vec_dec 32 raw 6 0) ?literal = false =>
              apply (scalar_fence_low7_mismatch raw literal opcode);
              let H := fresh "Hopcode_mismatch" in
              intro H; apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H
          | |- Sail.encdec_uop_backwards_matches _ = false =>
              exact (scalar_fence_not_utype raw opcode)
          | |- @eq_vec ?width (@subrange_vec_dec 32 raw 19 0) ?literal = false =>
              apply (scalar_fence_low20_mismatch raw literal);
              fence_different_field opcode
          | |- @eq_vec ?width (@subrange_vec_dec 32 raw 14 0) ?literal = false =>
              first [
                apply (ScalarAccessCsrDecodeRawPrefix.csr_raw_low15_field raw literal 0%N 7%N ltac:(lia));
                fence_different_field opcode
              | apply (ScalarAccessCsrDecodeRawPrefix.csr_raw_low15_field raw literal 12%N 3%N ltac:(lia));
                fence_different_field funct]
          | |- @eq_vec ?width (@subrange_vec_dec 32 raw 14 12) ?literal = false =>
              apply eq_vec_false_iff; rewrite sail_slice_funct3;
              change (bv_extract 12 3 raw <> literal); fence_different_field funct
          | |- @eq_vec ?width ?word ?literal = false =>
              constr_eq word raw;
              first [
                apply (scalar_fence_full_word_mismatch raw literal 0%N 7%N);
                rewrite opcode;
                let H := fresh "Hopcode_mismatch" in intro H;
                apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H
              | apply (scalar_fence_full_word_mismatch raw literal 12%N 3%N);
                rewrite funct;
                let H := fresh "Hfunct_mismatch" in intro H;
                apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H]
          | |- _ => reflexivity
          end].

Ltac scalar_fence_decoder_peel raw opcode funct :=
  first [
    lazymatch goal with
    | |- ST.Defs.bind (if ?test then ?yes else ST.returnM None)
        (fun w => match w with Some v => ST.returnM v | None => ?rest end) = _ =>
        refine (eq_trans (ScalarAccessCsrDecodeRawPrefix.csr_reject_option test yes rest
          ltac:(scalar_fence_reject_guard raw opcode funct)) _)
    end
  | lazymatch goal with
    | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
        refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
          ltac:(scalar_fence_reject_guard raw opcode funct)) _);
        try (etransitivity; [apply MulEquiv_DecodeFull.step_none_left|])
    end
  | lazymatch goal with
    | |- ST.Defs.bind
        (ST.Defs.bind (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Svinval)
          (ST.returnM ?test)) ?branch) ?k = _ =>
        refine (eq_trans (f_equal (fun decoded => ST.Defs.bind decoded k)
          (scalar_fence_skip_svinval test branch
            ltac:(scalar_fence_reject_guard raw opcode funct))) _);
        cbn beta iota zeta
    end
  | lazymatch goal with
    | |- ST.Defs.bind (if ?guard then _ else _) _ = _ =>
        idtac "unmatched FENCE guard" guard; fail 1
    | |- ?head _ _ = _ =>
        idtac "unmatched FENCE decoder head" head; fail 1
    end].

Local Ltac scalar_fence_decoder_skip_pause :=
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

Definition scalar_fence_decoder_prefix_4 (raw : word32) (fields : scalar_fence_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (destruct fields as [opcode funct];
    unfold Sail.ext_decode, Sail.encdec_backwards; cbn beta zeta;
    scalar_fence_decoder_peel raw opcode funct;
    rewrite MulEquiv_DecodeFull.skip_disabled_ntl at 1;
    (etransitivity; [apply MulEquiv_DecodeFull.step_none_left|]);
    scalar_fence_decoder_skip_pause; cbn beta iota zeta;
    do 4 (scalar_fence_decoder_peel raw opcode funct);
    reflexivity).
Defined.

Definition scalar_fence_decoder_prefix_16 (raw : word32) (fields : scalar_fence_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fence_decoder_prefix_4 raw fields;
    destruct fields as [opcode funct];
    do 12 (scalar_fence_decoder_peel raw opcode funct);
    reflexivity).
Defined.

Theorem scalar_fence_modes_fields_generated_decode mode pred succ rs rd :
  Sail.ext_decode (scalar_fence_modes_fields_word mode pred succ rs rd) =
    ST.returnM (scalar_fence_modes_fields_sail mode pred succ rs rd).
Proof.
  set (raw := scalar_fence_modes_fields_word mode pred succ rs rd).
  destruct (scalar_fence_modes_fields_projections mode pred succ rs rd)
    as (Hopcode & Hrd & Hfunct & Hrs & Hsucc & Hpred & Hmode).
  assert (Hfields : scalar_fence_decode_fields raw).
  { unfold scalar_fence_decode_fields, raw. now split. }
  scalar_csr_decoder_resume scalar_fence_decoder_prefix_16 raw Hfields.
  destruct Hfields as [opcode funct].
  do 13 (scalar_fence_decoder_peel raw opcode funct).
  destruct (bool_decide
      (mode = Z_to_bv 4 8 /\ pred = Z_to_bv 4 3 /\ succ = Z_to_bv 4 3 /\
       rs = Z_to_bv 5 0 /\ rd = Z_to_bv 5 0)) eqn:HTSO.
  - apply bool_decide_eq_true in HTSO.
    destruct HTSO as (-> & -> & -> & -> & ->).
    assert (Hraw : raw = Z_to_bv 32 0x8330000f).
    { unfold raw. rewrite scalar_fence_modes_fields_word_packed.
      vm_compute. reflexivity. }
    assert (Hexact : @eq_vec 32 raw (Z_to_bv 32 0x8330000f) = true).
    { apply eq_vec_true_iff. exact Hraw. }
    rewrite Hexact at 1. cbn beta iota zeta. reflexivity.
  - apply bool_decide_eq_false in HTSO.
    assert (Hraw_neq : raw <> Z_to_bv 32 0x8330000f).
    { intro Hraw. unfold raw in Hraw.
      assert (Hmode_tso : mode = Z_to_bv 4 8).
      { pose proof (f_equal (bv_extract 28 4) Hraw) as H.
        assert (Hl : bv_extract 28 4 (Z_to_bv 32 0x8330000f) = Z_to_bv 4 8)
          by (apply bv_eq; vm_compute; reflexivity).
        rewrite Hmode, Hl in H. exact H. }
      assert (Hpred_tso : pred = Z_to_bv 4 3).
      { pose proof (f_equal (bv_extract 24 4) Hraw) as H.
        assert (Hl : bv_extract 24 4 (Z_to_bv 32 0x8330000f) = Z_to_bv 4 3)
          by (apply bv_eq; vm_compute; reflexivity).
        rewrite Hpred, Hl in H. exact H. }
      assert (Hsucc_tso : succ = Z_to_bv 4 3).
      { pose proof (f_equal (bv_extract 20 4) Hraw) as H.
        assert (Hl : bv_extract 20 4 (Z_to_bv 32 0x8330000f) = Z_to_bv 4 3)
          by (apply bv_eq; vm_compute; reflexivity).
        rewrite Hsucc, Hl in H. exact H. }
      assert (Hrs_tso : rs = Z_to_bv 5 0).
      { pose proof (f_equal (bv_extract 15 5) Hraw) as H.
        assert (Hl : bv_extract 15 5 (Z_to_bv 32 0x8330000f) = Z_to_bv 5 0)
          by (apply bv_eq; vm_compute; reflexivity).
        rewrite Hrs, Hl in H. exact H. }
      assert (Hrd_tso : rd = Z_to_bv 5 0).
      { pose proof (f_equal (bv_extract 7 5) Hraw) as H.
        assert (Hl : bv_extract 7 5 (Z_to_bv 32 0x8330000f) = Z_to_bv 5 0)
          by (apply bv_eq; vm_compute; reflexivity).
        rewrite Hrd, Hl in H. exact H. }
      apply HTSO. repeat split; assumption. }
    assert (Hnot_exact : @eq_vec 32 raw (Z_to_bv 32 0x8330000f) = false).
    { apply eq_vec_false_iff. exact Hraw_neq. }
    rewrite Hnot_exact at 1. cbn beta iota zeta.
    assert (Hopcode_match : @eq_vec 7 (@subrange_vec_dec 32 raw 6 0)
      ('b"0001111") = true).
    { apply eq_vec_true_iff. rewrite (sail_low7 32).
      change (bv_extract 0 7 raw = Z_to_bv 7 0xf). exact Hopcode. }
    assert (Hfunct_match : @eq_vec 3 (@subrange_vec_dec 32 raw 14 12)
      ('b"000") = true).
    { apply eq_vec_true_iff. rewrite sail_slice_funct3.
      change (bv_extract 12 3 raw = Z_to_bv 3 0). exact Hfunct. }
    assert (Hmode_raw : @subrange_vec_dec 32 raw 31 28 = mode).
    { unfold raw. rewrite scalar_fence_slice_mode. exact Hmode. }
    assert (Hpred_raw : @subrange_vec_dec 32 raw 27 24 = pred).
    { unfold raw. rewrite scalar_fence_slice_pred. exact Hpred. }
    assert (Hsucc_raw : @subrange_vec_dec 32 raw 23 20 = succ).
    { unfold raw. rewrite scalar_fence_slice_succ. exact Hsucc. }
    assert (Hrs_raw : bv_extract 15 5 raw = rs).
    { unfold raw. exact Hrs. }
    assert (Hrd_raw : bv_extract 7 5 raw = rd).
    { unfold raw. exact Hrd. }
    lazymatch goal with
    | |- ST.Defs.bind (if ?guard then ?candidate else ST.returnM None) ?k = _ =>
        let Hguard := fresh "Hfence_guard" in
        assert (Hguard : guard = true) by
          (rewrite !andb_true_iff; repeat split;
           try apply MulEquiv_DecodeFull.reg_decoding_matches; assumption);
        rewrite Hguard at 1; cbn beta iota zeta;
        let Hcandidate := fresh "Hfence_candidate" in
        assert (Hcandidate : candidate = ST.returnM
          (Some (ST.FENCE (@subrange_vec_dec 32 raw 31 28,
            @subrange_vec_dec 32 raw 27 24, @subrange_vec_dec 32 raw 23 20,
            ST.Regidx (bv_extract 15 5 raw),
            ST.Regidx (bv_extract 7 5 raw))))) by
          (rewrite MulEquiv_DecodeFull.reg_decoding_id,
             MulEquiv_DecodeFull.reg_decoding_id;
           cbn beta iota zeta; rewrite sail_slice_rs1, sail_slice_rd; reflexivity);
        rewrite Hcandidate at 1; cbn beta iota zeta;
        rewrite !MulEquiv_DecodeFull.bind_return; cbn beta iota zeta;
        rewrite Hmode_raw, Hpred_raw, Hsucc_raw, Hrs_raw, Hrd_raw;
        destruct (bool_decide (mode = Z_to_bv 4 8 /\
          pred = Z_to_bv 4 3 /\ succ = Z_to_bv 4 3 /\
          rs = Z_to_bv 5 0 /\ rd = Z_to_bv 5 0)) eqn:Htso;
        [apply bool_decide_eq_true in Htso; contradiction|];
        unfold scalar_fence_modes_fields_sail; rewrite Htso; reflexivity
    | |- ST.Defs.bind ?computation _ = _ =>
        idtac "unmatched ordinary FENCE generated computation" computation; fail
    end.
Qed.

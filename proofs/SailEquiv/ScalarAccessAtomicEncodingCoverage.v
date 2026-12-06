(** * Canonical symbolic atomic words cover their selected opcode fields *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield MemComposition IrqEquivMtiComposition
  ScalarAccessAmoEncoding ScalarAccessAmoSailDecode AmoEquivRam ScalarAccessLrEncoding ScalarAccessScEncoding
  ScalarAccessLrWordEncoding ScalarAccessScWordEncoding.

Open Scope Z_scope.

Local Lemma split_word_at n m (w : bv (n + m)) :
  bv_concat (n + m) (bv_extract m n w) (bv_extract 0 m w) = w.
Proof.
  apply bv_eq. rewrite concat_unsigned_add, bv_extract_unsigned, bv_extract_0_unsigned.
  rewrite Z.shiftr_div_pow2 by lia.
  unfold bv_wrap, bv_modulus.
  pose proof (bv_unsigned_in_range (n + m) w) as [Hlo Hhi].
  change (bv_unsigned w < 2 ^ Z.of_N (n + m)) in Hhi.
  rewrite N2Z.inj_add, Z.pow_add_r in Hhi by lia.
  assert (Hm : 0 < 2 ^ Z.of_N m) by (apply Z.pow_pos_nonneg; lia).
  assert (Hupper : bv_unsigned w / 2 ^ Z.of_N m < 2 ^ Z.of_N n).
  { apply Z.div_lt_upper_bound; [exact Hm |]. now rewrite Z.mul_comm. }
  rewrite Z.mod_small.
  - pose proof (Z.div_mod (bv_unsigned w) (2 ^ Z.of_N m) ltac:(lia)) as Heq.
    nia.
  - split; [now apply Z.div_pos | exact Hupper].
Qed.

Local Lemma split_word_prefix n m k (w : bv k) :
  bv_concat (n + m) (bv_extract m n w) (bv_extract 0 m w) = bv_extract 0 (n + m) w.
Proof.
  pose proof (split_word_at n m (bv_extract 0 (n + m) w)) as H.
  rewrite !MemComposition.bv_extract_extract in H by lia.
  exact H.
Qed.

Local Lemma one_bit_word n (w : bv n) i :
  Z_to_bv 1 (if bv_bit w i then 1 else 0) = bv_extract i 1 w.
Proof.
  apply bv1_eq_of_bit.
  rewrite bv_bit_extract_gen by lia. rewrite N.add_0_r.
  destruct (bv_bit w i); reflexivity.
Qed.

Local Ltac join_atomic_slice n m w :=
  let H := fresh "Hjoin" in
  let width := eval compute in (n + m)%N in
  pose proof (split_word_prefix n m 32%N w) as H;
  change (bv_concat width (bv_extract m n w) (bv_extract 0 m w) =
    bv_extract 0 width w) in H;
  rewrite H;
  clear H.

Local Ltac join_atomic_fields w :=
  join_atomic_slice 5%N 7%N w;
  join_atomic_slice 3%N 12%N w;
  join_atomic_slice 5%N 15%N w;
  join_atomic_slice 5%N 20%N w;
  join_atomic_slice 1%N 25%N w;
  join_atomic_slice 1%N 26%N w;
  join_atomic_slice 5%N 27%N w;
  apply extract_all.

Theorem scalar_lr_d_encoding_coverage (w : word32) :
  bv_extract 0 7 w = Z_to_bv 7 0x2F ->
  bv_extract 12 3 w = Z_to_bv 3 3 ->
  bv_extract 27 5 w = Z_to_bv 5 2 ->
  bv_extract 20 5 w = Z_to_bv 5 0 ->
  scalar_lr_d_word (bv_bit w 26) (bv_bit w 25)
    (bv_extract 15 5 w) (bv_extract 7 5 w) = w.
Proof.
  intros Hopcode Hwidth Hfunct Hzero.
  unfold scalar_lr_d_word.
  rewrite <- Hopcode, <- Hwidth, <- Hfunct, <- Hzero.
  rewrite !one_bit_word. join_atomic_fields w.
Qed.

Theorem scalar_sc_d_encoding_coverage (w : word32) :
  bv_extract 0 7 w = Z_to_bv 7 0x2F ->
  bv_extract 12 3 w = Z_to_bv 3 3 ->
  bv_extract 27 5 w = Z_to_bv 5 3 ->
  scalar_sc_d_word (bv_bit w 26) (bv_bit w 25)
    (bv_extract 15 5 w) (bv_extract 20 5 w) (bv_extract 7 5 w) = w.
Proof.
  intros Hopcode Hwidth Hfunct.
  unfold scalar_sc_d_word.
  rewrite <- Hopcode, <- Hwidth, <- Hfunct.
  rewrite !one_bit_word. join_atomic_fields w.
Qed.

Theorem scalar_lr_w_encoding_coverage (w : word32) :
  bv_extract 0 7 w = Z_to_bv 7 0x2F ->
  bv_extract 12 3 w = Z_to_bv 3 2 ->
  bv_extract 27 5 w = Z_to_bv 5 2 ->
  bv_extract 20 5 w = Z_to_bv 5 0 ->
  scalar_lr_w_word (bv_bit w 26) (bv_bit w 25)
    (bv_extract 15 5 w) (bv_extract 7 5 w) = w.
Proof.
  intros Hopcode Hwidth Hfunct Hzero.
  unfold scalar_lr_w_word.
  rewrite <- Hopcode, <- Hwidth, <- Hfunct, <- Hzero.
  rewrite !one_bit_word. join_atomic_fields w.
Qed.

Theorem scalar_sc_w_encoding_coverage (w : word32) :
  bv_extract 0 7 w = Z_to_bv 7 0x2F ->
  bv_extract 12 3 w = Z_to_bv 3 2 ->
  bv_extract 27 5 w = Z_to_bv 5 3 ->
  scalar_sc_w_word (bv_bit w 26) (bv_bit w 25)
    (bv_extract 15 5 w) (bv_extract 20 5 w) (bv_extract 7 5 w) = w.
Proof.
  intros Hopcode Hwidth Hfunct.
  unfold scalar_sc_w_word.
  rewrite <- Hopcode, <- Hwidth, <- Hfunct.
  rewrite !one_bit_word. join_atomic_fields w.
Qed.

Theorem scalar_amo_encoding_coverage (w : word32) aw op :
  bv_extract 0 7 w = Z_to_bv 7 0x2F ->
  bv_extract 12 3 w = Z_to_bv 3 (scalar_amo_funct3_code aw) ->
  bv_extract 27 5 w = Z_to_bv 5 (scalar_amo_funct5_code op) ->
  scalar_amo_word aw op (bv_bit w 26) (bv_bit w 25)
    (bv_extract 15 5 w) (bv_extract 20 5 w) (bv_extract 7 5 w) = w.
Proof.
  intros Hopcode Hwidth Hfunct.
  unfold scalar_amo_word.
  rewrite <- Hopcode, <- Hwidth, <- Hfunct.
  rewrite !one_bit_word. join_atomic_fields w.
Qed.

Local Lemma scalar_decode_amo_op_funct5 funct5 op :
  decode_amo_op funct5 = Some op ->
  funct5 = scalar_amo_funct5_code op.
Proof.
  unfold decode_amo_op. destruct funct5 as [|p|p]; try discriminate.
  - now intros [= <-].
  - repeat match goal with
    | p : positive |- _ => destruct p; try discriminate
    end; now intros [= <-].
Qed.

Theorem scalar_decoded_amo_word (w : word32) aw op aq rl rd rs1 rs2 :
  bv_extract 0 7 w = Z_to_bv 7 0x2F ->
  decode32 w = Some (I_AMO aw op aq rl rd rs1 rs2) ->
  scalar_amo_word aw op aq rl rs1 rs2 rd = w.
Proof.
  intros Hopcode Hdecode.
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode.
  rewrite Hopcode in Hdecode.
  change (bv_unsigned (Z_to_bv 7 0x2F)) with 0x2F in Hdecode.
  cbn iota in Hdecode.
  remember (bv_unsigned (bv_extract 12 3 w)) as width eqn:Hwidth.
  destruct width as [|[p|p|]|p]; try discriminate.
  all: destruct p; try discriminate.
  all: destruct (bool_decide (bv_unsigned (bv_extract 27 5 w) = 2))
         in Hdecode; [destruct (bool_decide (bv_unsigned (bv_extract 20 5 w) = 0))
                       in Hdecode; discriminate|].
  all: destruct (bool_decide (bv_unsigned (bv_extract 27 5 w) = 3))
         in Hdecode; try discriminate.
  all: destruct (decode_amo_op (bv_unsigned (bv_extract 27 5 w))) as [amo|]
         eqn:Hfunct in Hdecode; try discriminate.
  all: injection Hdecode as <- <- <- <- <- <- <-.
  all: apply scalar_amo_encoding_coverage; [exact Hopcode| |].
  all: try solve [apply bv_eq; exact (eq_sym Hwidth)].
  all: apply bv_eq; rewrite (scalar_decode_amo_op_funct5 _ _ Hfunct);
    destruct amo; reflexivity.
Qed.

Theorem scalar_decoded_amo_sail_decode (w : word32) aw op aq rl rd rs1 rs2 :
  bv_extract 0 7 w = Z_to_bv 7 0x2F ->
  decode32 w = Some (I_AMO aw op aq rl rd rs1 rs2) ->
  Sail.ext_decode w =
    ST.returnM (ST.AMO (sail_amoop_of_vm op, aq, rl, ST.Regidx rs2,
      ST.Regidx rs1, sail_amo_width aw, ST.Regidx rd)).
Proof.
  intros Hopcode Hdecode.
  rewrite <- (scalar_decoded_amo_word w _ _ _ _ _ _ _ Hopcode Hdecode).
  apply sail_decode_amo_symbolic.
Qed.

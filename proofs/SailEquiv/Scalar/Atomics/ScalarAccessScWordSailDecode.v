(** * Symbolic generated decode for SC.W *)
From Stdlib Require Import Bool ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailWordOps Bitfield
  MemComposition MulEquiv_DecodeFull ScalarAccessFpSignDecode
  ScalarAccessScWordEncoding ScalarAccessLrEncoding ScalarAccessLrWordEncoding ScalarAccessAmoDecodeHelpers.

Open Scope Z_scope.

Local Lemma scalar_sc_w_not_zicbop aq rl rs1 rs2 rd :
  @eq_vec 15 (@subrange_vec_dec 32 (scalar_sc_w_word aq rl rs1 rs2 rd) 14 0)
    (Z_to_bv 15 0x6013) = false.
Proof.
  apply eq_vec_false_iff. rewrite (sail_low15 32).
  intro Heq. apply (f_equal (bv_extract 0 7)) in Heq.
  rewrite MemComposition.bv_extract_extract in Heq by lia.
  change (bv_extract 0 7 (scalar_sc_w_word aq rl rs1 rs2 rd) =
    bv_extract 0 7 (Z_to_bv 15 0x6013)) in Heq.
  rewrite scalar_sc_w_opcode in Heq.
  apply (f_equal bv_unsigned) in Heq. vm_compute in Heq. discriminate Heq.
Qed.

Local Opaque scalar_sc_w_word.

Local Ltac sc_skip_candidate :=
  amo_decode_skip_candidate scalar_sc_w_opcode scalar_sc_w_funct3
    scalar_sc_w_funct5 scalar_sc_w_rs2.

Local Lemma sc_w_bit14 aq rl rs1 rs2 rd :
  bv_extract 14 1 (scalar_sc_w_word aq rl rs1 rs2 rd) = Z_to_bv 1 0.
Proof.
  rewrite <- (MemComposition.bv_extract_extract 2 1 12 3 32 _ ltac:(lia)).
  rewrite scalar_sc_w_funct3. apply bv_eq. reflexivity.
Qed.

Local Ltac sc_rewrite_fields :=
  cbn [Sail.encdec_reg_backwards_matches];
  repeat first
    [ rewrite (sail_low7 32), scalar_sc_w_opcode
    | progress (amo_decode_field 31 27; rewrite scalar_sc_w_funct5)
    | progress (amo_decode_field 24 20; rewrite scalar_sc_w_rs2)
    | progress (amo_decode_field 19 15; rewrite scalar_sc_w_rs1)
    | progress (amo_decode_field 14 14; rewrite sc_w_bit14)
    | progress (amo_decode_field 13 12; rewrite scalar_sc_w_width_bits)
    | progress (amo_decode_field 11 7; rewrite scalar_sc_w_rd)
    | progress (amo_decode_field 26 26; rewrite scalar_sc_w_aq)
    | progress (amo_decode_field 25 25; rewrite scalar_sc_w_rl) ];
  repeat rewrite amo_decode_bit_matches.

(** Generated decoder skips the identical pre-AMO candidate prefix used by
    LR.D, rejects its immediately preceding LOADRES arm on funct5/rs2, and
    accepts the following STORECON arm. The Zalrsc support and W4 width facts
    are reused from the LR symbolic decoder setup. *)
Theorem sail_decode_sc_w_symbolic aq rl rs1 rs2 rd :
  Sail.ext_decode (scalar_sc_w_word aq rl rs1 rs2 rd) =
    ST.returnM (ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1, 4, ST.Regidx rd)).
Proof.
  unfold Sail.ext_decode, Sail.encdec_backwards; cbn beta zeta.
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
      refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
        ltac:(apply Bool.andb_false_iff; right; apply scalar_sc_w_not_zicbop)) _);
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
  repeat sc_skip_candidate.
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
      let H := fresh "Hsc" in
      assert (H : test = true) by (sc_rewrite_fields; reflexivity);
      refine (eq_trans (amo_decode_select_candidate test yes no k H) _);
      clear H
  end.
  lazymatch goal with
  | |- ST.Defs.bind ?body ?k = _ =>
      assert (Hpayload : body = ST.returnM
        (Some (ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1, 4, ST.Regidx rd)))) by
        (sc_rewrite_fields; rewrite !amo_decode_bit_value,
          ScalarAccessLrEncoding.scalar_lr_d_zalrsc_enabled,
          ScalarAccessLrWordEncoding.scalar_lr_w_sail_width_is_4,
          !MulEquiv_DecodeFull.reg_decoding_id; reflexivity);
      rewrite Hpayload
  end.
  reflexivity.
Qed.

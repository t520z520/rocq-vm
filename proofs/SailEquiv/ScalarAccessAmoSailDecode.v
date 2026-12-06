(** * Symbolic generated decode for AMO.W/D *)
From Stdlib Require Import Bool ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailWordOps Bitfield
  MemComposition MulEquiv_DecodeFull ScalarAccessFpSignDecode
  ScalarAccessAmoEncoding ScalarAccessAmoDecodeHelpers AmoEquivRam.
From RocqVM.ISA Require Import Ast.

Open Scope Z_scope.

Local Lemma scalar_amo_not_zicbop aw op aq rl rs1 rs2 rd :
  @eq_vec 15 (@subrange_vec_dec 32 (scalar_amo_word aw op aq rl rs1 rs2 rd) 14 0)
    (Z_to_bv 15 0x6013) = false.
Proof.
  apply eq_vec_false_iff. rewrite (sail_low15 32).
  intro Heq. apply (f_equal (bv_extract 0 7)) in Heq.
  rewrite MemComposition.bv_extract_extract in Heq by lia.
  change (bv_extract 0 7 (scalar_amo_word aw op aq rl rs1 rs2 rd) =
    bv_extract 0 7 (Z_to_bv 15 0x6013)) in Heq.
  rewrite scalar_amo_opcode in Heq.
  apply (f_equal bv_unsigned) in Heq. vm_compute in Heq. discriminate Heq.
Qed.

Local Opaque scalar_amo_word.

Local Ltac amo_skip_candidate :=
  amo_decode_skip_candidate scalar_amo_opcode scalar_amo_funct3
    scalar_amo_funct5 scalar_amo_rs2.


Local Lemma amo_op_matches op :
  Sail.encdec_amoop_backwards_matches (Z_to_bv 5 (scalar_amo_funct5_code op)) = true.
Proof. destruct op; vm_compute; reflexivity. Qed.

Local Lemma amo_op_decodes op :
  Sail.encdec_amoop_backwards (Z_to_bv 5 (scalar_amo_funct5_code op)) =
    ST.returnM (sail_amoop_of_vm op).
Proof. destruct op; vm_compute; reflexivity. Qed.

Local Lemma amo_width_matches aw :
  Sail.width_enc_wide_backwards_matches (Z_to_bv 3 (scalar_amo_funct3_code aw)) = true.
Proof. destruct aw; vm_compute; reflexivity. Qed.

Definition sail_amo_width (aw : AtomicWidth) : Z := match aw with AW4 => 4 | AW8 => 8 end.

Local Lemma amo_width_decodes aw :
  Sail.width_enc_wide_backwards (Z_to_bv 3 (scalar_amo_funct3_code aw)) =
    ST.returnM (sail_amo_width aw).
Proof. destruct aw; vm_compute; reflexivity. Qed.

Local Lemma amo_is_enabled aw op rs2 rd :
  Sail.amo_encoding_valid (sail_amo_width aw) (sail_amoop_of_vm op)
    (ST.Regidx rs2) (ST.Regidx rd) = ST.returnM true.
Proof. destruct aw, op; vm_compute; reflexivity. Qed.

Local Ltac amo_rewrite_fields :=
  cbn [Sail.encdec_reg_backwards_matches];
  repeat first
    [ rewrite (sail_low7 32), scalar_amo_opcode
    | progress (amo_decode_field 31 27; rewrite scalar_amo_funct5)
    | progress (amo_decode_field 24 20; rewrite scalar_amo_rs2)
    | progress (amo_decode_field 19 15; rewrite scalar_amo_rs1)
    | progress (amo_decode_field 14 12; rewrite scalar_amo_funct3)
    | progress (amo_decode_field 11 7; rewrite scalar_amo_rd)
    | progress (amo_decode_field 26 26; rewrite scalar_amo_aq)
    | progress (amo_decode_field 25 25; rewrite scalar_amo_rl) ];
  repeat rewrite amo_decode_bit_matches.

Theorem sail_decode_amo_symbolic aw op aq rl rs1 rs2 rd :
  Sail.ext_decode (scalar_amo_word aw op aq rl rs1 rs2 rd) = ST.returnM
    (ST.AMO (sail_amoop_of_vm op, aq, rl, ST.Regidx rs2, ST.Regidx rs1,
      sail_amo_width aw, ST.Regidx rd)).
Proof.
  unfold Sail.ext_decode, Sail.encdec_backwards; cbn beta zeta.
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
      refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
        ltac:(apply Bool.andb_false_iff; right; apply scalar_amo_not_zicbop)) _);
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
  repeat amo_skip_candidate.
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
      let H := fresh "Hamo" in
      assert (H : test = true) by
        (amo_rewrite_fields; rewrite amo_op_matches, amo_width_matches; reflexivity);
      refine (eq_trans (amo_decode_select_candidate test yes no k H) _);
      clear H
  end.
  lazymatch goal with
  | |- ST.Defs.bind ?body ?k = _ =>
      assert (Hpayload : body = ST.returnM (Some
        (ST.AMO (sail_amoop_of_vm op, aq, rl, ST.Regidx rs2, ST.Regidx rs1,
          sail_amo_width aw, ST.Regidx rd)))) by
        (amo_rewrite_fields; rewrite !amo_decode_bit_value, amo_op_decodes, amo_width_decodes,
          !MulEquiv_DecodeFull.reg_decoding_id;
          cbn [ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm];
          cbn beta iota zeta; rewrite amo_is_enabled; reflexivity);
      rewrite Hpayload
  end.
  reflexivity.
Qed.

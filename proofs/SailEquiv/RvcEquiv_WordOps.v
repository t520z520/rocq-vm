From Stdlib Require Import ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailWordOps Bitfield
  JumpAlignment RvcDecode DecodedBaseALU RvcAddiComposition RvcEquiv_MoreOps
  RvcEquiv_AluMacro.

Open Scope Z_scope.

Local Ltac solve_half_slice :=
  unfold subrange_vec_dec;
  rewrite autocast_refl;
  unfold to_word_idx;
  rewrite MachineWord.cast_idx_refl;
  reflexivity.

Local Lemma rvc_slice_11_10 (h : word16) :
  @subrange_vec_dec 16 h 11 10 = bv_extract 10 2 h.
Proof. solve_half_slice. Qed.

Local Lemma rvc_slice_9_7 (h : word16) :
  @subrange_vec_dec 16 h 9 7 = bv_extract 7 3 h.
Proof. solve_half_slice. Qed.

Local Lemma rvc_slice_15_10 (h : word16) :
  @subrange_vec_dec 16 h 15 10 = bv_extract 10 6 h.
Proof. solve_half_slice. Qed.

Local Lemma rvc_slice_6_5 (h : word16) :
  @subrange_vec_dec 16 h 6 5 = bv_extract 5 2 h.
Proof. solve_half_slice. Qed.

Local Lemma rvc_slice_4_2 (h : word16) :
  @subrange_vec_dec 16 h 4 2 = bv_extract 2 3 h.
Proof. solve_half_slice. Qed.

Local Lemma addi16sp_imm6_slice (h : word16) :
  @concat_vec 5 1
    (@concat_vec 4 1
      (@concat_vec 3 1
        (@concat_vec 1 2 (@subrange_vec_dec 16 h 12 12) (@subrange_vec_dec 16 h 4 3))
        (@subrange_vec_dec 16 h 5 5))
      (@subrange_vec_dec 16 h 2 2))
    (@subrange_vec_dec 16 h 6 6) = rvc_addi16sp_imm6 h.
Proof.
  unfold subrange_vec_dec, rvc_addi16sp_imm6.
  repeat rewrite autocast_refl.
  unfold to_word_idx.
  repeat rewrite MachineWord.cast_idx_refl.
  reflexivity.
Qed.

Local Lemma reg_decoding_id (r : reg_id) :
  Sail.encdec_reg_backwards r = ST.returnM (ST.Regidx r).
Proof.
  unfold Sail.encdec_reg_backwards. cbn [Sail.base_E_enabled].
  change (ST.returnM (ST.Regidx (TypeCasts.autocast (T := Values.mword)
    (@subrange_vec_dec 5 r 4 0))) = ST.returnM (ST.Regidx r)).
  now rewrite TypeCasts.autocast_refl, (sail_low5 5), extract_all.
Qed.

Local Ltac run_return :=
  eapply sail_run_bind; [apply SailRunRet | cbn beta iota zeta].

Local Ltac reduce_word_test :=
  match goal with
  | |- context [@eq_vec ?width (Z_to_bv ?bits ?value) ?pattern] =>
    let flag := eval vm_compute in (@eq_vec width (Z_to_bv bits value) pattern) in
    let Htest := fresh "Htest" in
    assert (Htest : @eq_vec width (Z_to_bv bits value) pattern = flag)
      by reflexivity;
    rewrite Htest;
    clear Htest
  end.

Local Ltac run_quadrant_one_prefix Hn :=
  repeat reduce_word_test;
  rewrite !Bool.andb_false_r, !Bool.andb_true_r;
  cbn beta iota zeta;
  run_return;
  eapply sail_run_bind; [exact Hn|cbn beta iota zeta];
  repeat run_return.

Lemma vm_decode_c_addiw h :
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 1 ->
  bv_unsigned (bv_extract 7 5 h) <> 0 ->
  decode16 h = Some (I_OpImm32 Alu32ADD (bv_extract 7 5 h)
    (bv_extract 7 5 h) (sext64 (rvc_imm6 h))).
Proof.
  intros Hq Hf Hnz. unfold decode16, rvc_imm6.
  rewrite Hq, Hf.
  change (bv_unsigned (Z_to_bv 2 1)) with 1.
  change (bv_unsigned (Z_to_bv 3 1)) with 1.
  rewrite (bool_decide_eq_false_2 _ Hnz). reflexivity.
Qed.

Theorem sail_decode_c_addiw_runs fallback s h :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 1 ->
  bv_unsigned (bv_extract 7 5 h) <> 0 ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (ST.C_ADDIW (rvc_imm6 h, ST.Regidx (bv_extract 7 5 h))) s tr.
Proof.
  intros Hc Hq Hf Hnz.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hn].
  destruct (sail_run_and_boolM_zca_right fallback s Hc) as [tz Hz].
  assert (Hs_q : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 1)
    by now rewrite sail_half_low2.
  assert (Hs_f : @subrange_vec_dec 16 h 15 13 = Z_to_bv 3 1)
    by now rewrite sail_half_funct3.
  unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  cbn beta zeta. eexists.
  rewrite Hs_q, Hs_f.
  run_quadrant_one_prefix Hn.
  rewrite sail_half_rd.
  cbn iota.
  rewrite ?reg_decoding_id.
  assert (Hrd : ST.Regidx (bv_extract 7 5 h) <> Sail.zreg).
  { intro Heq. apply Hnz.
    exact (f_equal (fun r => match r with ST.Regidx x => bv_unsigned x end) Heq). }
  eapply sail_run_bind.
  - run_return.
    lazymatch goal with
    | |- sail_run _ (ST.Defs.bind (ST.Defs.and_boolM (ST.returnM ?guard) _) _) _ _ _ _ =>
      replace guard with true by
        (symmetry; unfold Instances.generic_neq, Instances.generic_eq;
          now apply Bool.negb_true_iff, bool_decide_eq_false_2)
    end.
    eapply sail_run_bind.
    + unfold ST.Defs.and_boolM at 1.
      eapply sail_run_bind; [apply SailRunRet | exact Hz].
    + cbn beta iota zeta.
      rewrite sail_half_imm_bit, sail_half_imm_low. apply SailRunRet.
  - cbn beta iota zeta. apply SailRunRet.
Qed.

Lemma vm_decode_c_reg_word h subop :
  subop = 0 \/ subop = 1 ->
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 4 ->
  bv_extract 10 2 h = Z_to_bv 2 3 ->
  bv_extract 10 6 h = Z_to_bv 6 39 ->
  bv_extract 5 2 h = Z_to_bv 2 subop ->
  let rd := rvc_reg (bv_extract 7 3 h) in
  let rs2 := rvc_reg (bv_extract 2 3 h) in
  let alu := match subop with 0 => Alu32SUB | _ => Alu32ADD end in
  decode16 h = Some (I_Op32 alu rd rd rs2).
Proof.
  intros Hcase Hq Hf Hsub Htop Hfun rd rs2 alu.
  assert (Hb : bv_bit h 12 = bv_bit (bv_extract 10 6 h) 2).
  { unfold bv_bit. rewrite bv_extract_unsigned, bv_wrap_spec by discriminate || lia.
    rewrite bool_decide_eq_true_2 by reflexivity.
    cbn [andb]. rewrite Z.shiftr_spec by discriminate || lia. reflexivity. }
  unfold decode16, alu.
  rewrite Hq, Hf, Hsub, Hb, Htop, Hfun.
  destruct Hcase as [-> | ->]; reflexivity.
Qed.

Theorem sail_decode_c_reg_word_runs fallback s h subop :
  subop = 0 \/ subop = 1 ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 4 ->
  bv_extract 10 2 h = Z_to_bv 2 3 ->
  bv_extract 10 6 h = Z_to_bv 6 39 ->
  bv_extract 5 2 h = Z_to_bv 2 subop ->
  let args := (ST.Cregidx (bv_extract 7 3 h), ST.Cregidx (bv_extract 2 3 h)) in
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (match subop with 0 => ST.C_SUBW args | _ => ST.C_ADDW args end) s tr.
Proof.
  intros Hcase Hc Hq Hf Hsub Htop Hfun args.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hn].
  destruct (sail_run_and_boolM_zca_right fallback s Hc) as [tz Hz].
  destruct (sail_nested_zca_rejects fallback s
    (@neq_vec 6 (rvc_addi16sp_imm6 h) ('b"000000")) Hc) as [tx Hx].
  unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  cbn beta zeta.
  assert (Hs_q : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 1)
    by now rewrite sail_half_low2.
  assert (Hs_f : @subrange_vec_dec 16 h 15 13 = Z_to_bv 3 4)
    by now rewrite sail_half_funct3.
  assert (Hs_sub : @subrange_vec_dec 16 h 11 10 = Z_to_bv 2 3)
    by now rewrite rvc_slice_11_10.
  assert (Hs_top : @subrange_vec_dec 16 h 15 10 = Z_to_bv 6 39)
    by now rewrite rvc_slice_15_10.
  assert (Hs_fun : @subrange_vec_dec 16 h 6 5 = Z_to_bv 2 subop)
    by now rewrite rvc_slice_6_5.
  destruct Hcase as [-> | ->].
  all: eexists; rewrite Hs_q, Hs_f, Hs_sub, Hs_top, Hs_fun.
  all: run_quadrant_one_prefix Hn.
  all: rewrite addi16sp_imm6_slice.
  all: lazymatch goal with
  | |- sail_run _ (ST.Defs.bind (ST.Defs.and_boolM (ST.Defs.and_boolM (ST.returnM ?test) _)
      (ST.returnM ?guard)) _) _ _ _ _ =>
    replace guard with false by reflexivity;
    eapply sail_run_bind; [exact Hx|cbn beta iota zeta]
  end.
  all: repeat run_return.
  all: assert (Hr1 : Sail.encdec_creg_backwards_matches
    (@subrange_vec_dec 16 h 9 7) = true) by reflexivity.
  all: assert (Hr2 : Sail.encdec_creg_backwards_matches
    (@subrange_vec_dec 16 h 4 2) = true) by reflexivity.
  all: rewrite ?Hr1, ?Hr2; cbn beta iota zeta.
  all: eapply sail_run_bind;
    [ eapply sail_run_bind; [exact Hz|cbn beta iota zeta];
      rewrite rvc_slice_9_7, rvc_slice_4_2; apply SailRunRet
    | cbn beta iota zeta; apply SailRunRet ].
Qed.

Theorem rvc_c_addiw_encoding raw :
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 1 ->
  bv_unsigned (bv_extract 7 5 raw) <> 0 ->
  let rd := bv_extract 7 5 raw in
  let imm := rvc_imm6 raw in
  rvc_alu_encoding raw (ST.C_ADDIW (imm, ST.Regidx rd))
    (RvcBaseALU (BaseAddIW (@Sail.sign_extend' 6 12 imm) rd)) rd.
Proof.
  intros Hq Hf Hnz rd imm. constructor.
  - unfold is_compressed. now rewrite Hq.
  - cbn [vm_rvc_body vm_base_alu]. rewrite <- sext64_sign_extend12.
    now apply vm_decode_c_addiw.
  - intros s Hc. now apply sail_decode_c_addiw_runs.
  - reflexivity.
Qed.

Theorem rvc_c_reg_word_encoding raw subop :
  subop = 0 \/ subop = 1 ->
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 4 ->
  bv_extract 10 2 raw = Z_to_bv 2 3 ->
  bv_extract 10 6 raw = Z_to_bv 6 39 ->
  bv_extract 5 2 raw = Z_to_bv 2 subop ->
  let r1 := bv_extract 7 3 raw in
  let r2 := bv_extract 2 3 raw in
  let args := (ST.Cregidx r1, ST.Cregidx r2) in
  let ins := match subop with 0 => ST.C_SUBW args | _ => ST.C_ADDW args end in
  let op := match subop with 0 => ST.SUBW | _ => ST.ADDW end in
  rvc_alu_encoding raw ins (RvcBaseALU (BaseRegW op (rvc_reg r1) (rvc_reg r2))) (rvc_reg r1).
Proof.
  intros Hcase Hq Hf Hsub Htop Hfun r1 r2 args ins op. constructor.
  - unfold is_compressed. now rewrite Hq.
  - pose proof (vm_decode_c_reg_word raw subop Hcase Hq Hf Hsub Htop Hfun) as Hdec.
    unfold op. destruct Hcase as [-> | ->]; exact Hdec.
  - intros s Hc. now apply sail_decode_c_reg_word_runs.
  - unfold ins, args, op. destruct Hcase as [-> | ->]; cbn beta iota zeta;
      lazymatch goal with
      | |- _ = ?rhs =>
        first [change (ST.returnM (Sail.execute_C_SUBW (ST.Cregidx r1) (ST.Cregidx r2)) = rhs);
               unfold Sail.execute_C_SUBW
              |change (ST.returnM (Sail.execute_C_ADDW (ST.Cregidx r1) (ST.Cregidx r2)) = rhs);
               unfold Sail.execute_C_ADDW]
      end;
      now rewrite !sail_creg2reg_rvc_reg.
Qed.

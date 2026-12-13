From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Decode Hart IntArith FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge
  SailWordOps Bitfield JumpAlignment RamReadAdapter RvcDecode RvcAddiComposition DecodedBaseALU
  RvcAddiFullComposition SailMacro SeqMacro PCBridge ClockBridge ActiveOpImm SailIrqUpdate
  RamChunks BareFetch RvcHalfwordComposition.

Open Scope Z_scope.

Local Lemma reg_decoding_id (r : reg_id) :
  Sail.encdec_reg_backwards r = ST.returnM (ST.Regidx r).
Proof.
  change (Sail.encdec_reg_backwards r = ST.returnM (ST.Regidx r)).
  unfold Sail.encdec_reg_backwards. cbn [Sail.base_E_enabled].
  change (ST.returnM (ST.Regidx (TypeCasts.autocast (T := Values.mword)
    (@subrange_vec_dec 5 r 4 0))) = ST.returnM (ST.Regidx r)).
  now rewrite TypeCasts.autocast_refl, (sail_low5 5), extract_all.
Qed.

Theorem vm_decode_c_li h :
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 2 ->
  decode16 h =
    Some (I_OpImm AluADD (bv_extract 7 5 h) rvc_x0 (sext64 (rvc_imm6 h))).
Proof.
  intros Hq Hf. unfold decode16. rewrite Hq, Hf. reflexivity.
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

Theorem sail_decode_c_li_runs fallback s h :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 2 ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (ST.C_LI (rvc_imm6 h, ST.Regidx (bv_extract 7 5 h))) s tr.
Proof.
  intros Hc Hq Hf.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hn].
  destruct (sail_zca_check_runs fallback s Hc) as [tz Hz].
  unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  cbn beta zeta. eexists.
  assert (Hs_q : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 1) by now rewrite sail_half_low2.
  assert (Hs_f : @subrange_vec_dec 16 h 15 13 = Z_to_bv 3 2) by now rewrite sail_half_funct3.
  rewrite Hs_q, Hs_f.
  repeat reduce_word_test.
  rewrite !Bool.andb_false_r, !Bool.andb_true_r.
  cbn beta iota zeta.
  run_return.
  eapply sail_run_bind; [exact Hn | cbn beta iota zeta].
  repeat run_return.
  assert (Hreg : Sail.encdec_reg_backwards_matches
    (@subrange_vec_dec 16 h 11 7) = true) by reflexivity.
  rewrite Hreg. cbn iota.
  eapply sail_run_bind.
  - rewrite sail_half_rd, reg_decoding_id.
    eapply sail_run_bind; [apply SailRunRet | cbn beta].
    eapply sail_run_bind; [exact Hz |].
    cbn beta iota zeta. apply SailRunRet.
  - cbn beta iota zeta.
    rewrite sail_half_imm_bit, sail_half_imm_low.
    apply SailRunRet.
Qed.

Theorem c_li_decode_agrees fallback s h :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 2 ->
  decode16 h =
    Some (I_OpImm AluADD (bv_extract 7 5 h) rvc_x0 (sext64 (rvc_imm6 h))) /\
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (ST.C_LI (rvc_imm6 h, ST.Regidx (bv_extract 7 5 h))) s tr.
Proof.
  intros Hc Hq Hf. split.
  - now apply vm_decode_c_li.
  - now apply sail_decode_c_li_runs.
Qed.

Definition rvc_addi4spn_imm8 (h : word16) : bv 8 :=
  bv_concat 8
    (bv_concat 7 (bv_concat 6 (bv_extract 7 4 h) (bv_extract 11 2 h))
      (bv_extract 5 1 h))
    (bv_extract 6 1 h).

Local Ltac solve_half_slice :=
  unfold subrange_vec_dec;
  rewrite autocast_refl;
  unfold to_word_idx;
  rewrite MachineWord.cast_idx_refl;
  reflexivity.

Local Lemma addi4spn_imm8_slice (h : word16) :
  @concat_vec 7 1
    (@concat_vec 6 1
      (@concat_vec 4 2 (@subrange_vec_dec 16 h 10 7) (@subrange_vec_dec 16 h 12 11))
      (@subrange_vec_dec 16 h 5 5))
    (@subrange_vec_dec 16 h 6 6) = rvc_addi4spn_imm8 h.
Proof. unfold rvc_addi4spn_imm8. solve_half_slice. Qed.

Theorem sail_decode_c_addi4spn_runs fallback s h :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 0 ->
  bv_extract 13 3 h = Z_to_bv 3 0 ->
  rvc_addi4spn_imm8 h <> Z_to_bv 8 0 ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (ST.C_ADDI4SPN (ST.Cregidx (bv_extract 2 3 h), rvc_addi4spn_imm8 h)) s tr.
Proof.
  intros Hc Hq Hf Himm.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hn].
  destruct (sail_run_and_boolM_zca_right fallback s Hc) as [tz Hz].
  unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  cbn beta zeta. eexists.
  assert (Hs_q : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 0) by now rewrite sail_half_low2.
  assert (Hs_f : @subrange_vec_dec 16 h 15 13 = Z_to_bv 3 0) by now rewrite sail_half_funct3.
  rewrite Hs_q, Hs_f.
  repeat reduce_word_test.
  rewrite !Bool.andb_false_r, !Bool.andb_true_r.
  cbn beta iota zeta.
  run_return.
  eapply sail_run_bind; [exact Hn | cbn beta iota zeta].
  assert (Hreg : Sail.encdec_creg_backwards_matches
    (@subrange_vec_dec 16 h 4 2) = true) by reflexivity.
  rewrite Hreg. cbn iota.
  rewrite addi4spn_imm8_slice.
  assert (Hnz : @neq_vec 8 (rvc_addi4spn_imm8 h) ('b"00000000") = true).
  { unfold neq_vec. apply Bool.negb_true_iff, eq_vec_false_iff. exact Himm. }
  eapply sail_run_bind.
  - eapply sail_run_bind.
    + lazymatch goal with
      | |- sail_run _ (ST.Defs.and_boolM (ST.returnM (?test)) _) _ _ _ _ =>
        replace test with true by (symmetry; exact Hnz)
      end.
      exact Hz.
    + cbn beta iota zeta. apply SailRunRet.
  - cbn beta iota zeta.
    apply SailRunRet.
Qed.

(* Follow the one ExecuteAs returned by compressed integer wrappers. *)
Definition execute_compressed_integer (ins : ST.instruction) : ST.M ST.ExecutionResult :=
  ST.Defs.bind (Sail.execute ins)
    (fun result => match result with
                   | ST.ExecuteAs base => Sail.execute base
                   | _ => ST.returnM result
                   end).

Theorem c_li_decode_execute_agrees fallback h s raw :
  R_xregs h s ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 2 ->
  let rd := bv_extract 7 5 raw in
  let imm := rvc_imm6 raw in
  let value := eval_alu64 AluADD (read_xreg h rvc_x0) (sext64 imm) in
  decode16 raw = Some (I_OpImm AluADD rd rvc_x0 (sext64 imm)) /\
  exists tr,
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.ext_decode_compressed raw) execute_compressed_integer)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd value) tr /\
    R_xregs (write_xreg h rd value) (sail_xwrite s rd value).
Proof.
  intros Hx Hc Hq Hf rd imm value.
  destruct (c_li_decode_agrees fallback s raw Hc Hq Hf) as [Hd [td Hrun]].
  split; [exact Hd|].
  pose (body := BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rvc_x0).
  destruct (execute_base_alu_body fallback body h s rd Hx) as [te He].
  assert (Hv : base_alu_value body h = value).
  { unfold body, value. cbn [base_alu_value].
    now rewrite sext64_sign_extend12. }
  exists (td ++ te)%list. split; [|now apply R_xregs_write].
  eapply sail_run_bind; [exact Hrun|].
  rewrite <- Hv. exact He.
Qed.

Lemma sail_creg2reg_rvc_reg (r : bv 3) :
  Sail.creg2reg_idx (ST.Cregidx r) = ST.Regidx (rvc_reg r).
Proof.
  pose proof (bv_unsigned_in_range 3 r) as Hr.
  change (0 <= bv_unsigned r < 8) in Hr.
  assert (Hv : bv_unsigned r = 0 \/ bv_unsigned r = 1 \/ bv_unsigned r = 2 \/
    bv_unsigned r = 3 \/ bv_unsigned r = 4 \/ bv_unsigned r = 5 \/
    bv_unsigned r = 6 \/ bv_unsigned r = 7) by lia.
  destruct Hv as [Hv|[Hv|[Hv|[Hv|[Hv|[Hv|[Hv|Hv]]]]]]];
    let digit := lazymatch type of Hv with _ = ?digit => digit end in
    replace r with (Z_to_bv 3 digit) by (apply bv_eq; symmetry; exact Hv);
    reflexivity.
Qed.

Definition rvc_addi4spn_offset (raw : word16) : bv 10 :=
  bv_concat 10 (rvc_addi4spn_imm8 raw) (Z_to_bv 2 0).

Local Lemma rvc_addi4spn_offset_encoding raw :
  rvc_addi4spn_offset raw =
    bv_concat 10 (bv_extract 7 4 raw)
      (bv_concat 6 (bv_extract 11 2 raw)
        (bv_concat 4 (bv_extract 5 1 raw)
          (bv_concat 3 (bv_extract 6 1 raw) (Z_to_bv 2 0)))).
Proof.
  apply bv_eq. unfold rvc_addi4spn_offset, rvc_addi4spn_imm8.
  repeat rewrite bv_concat_unsigned by reflexivity.
  change (bv_unsigned (Z_to_bv 2 0)) with 0.
  repeat rewrite Z.lor_0_r.
  repeat rewrite Z.shiftl_lor.
  repeat rewrite Z.shiftl_shiftl by lia.
  repeat rewrite <- Z.lor_assoc.
  reflexivity.
Qed.

Theorem vm_decode_c_addi4spn_offset raw :
  bv_extract 0 2 raw = Z_to_bv 2 0 ->
  bv_extract 13 3 raw = Z_to_bv 3 0 ->
  rvc_addi4spn_imm8 raw <> Z_to_bv 8 0 ->
  decode16 raw = Some (I_OpImm AluADD (rvc_reg (bv_extract 2 3 raw))
                                rvc_x2 (zext64 (rvc_addi4spn_offset raw))).
Proof.
  intros Hq Hf Hnz.
  unfold decode16. rewrite Hq, Hf. cbn iota.
  change (bv_unsigned (Z_to_bv 2 0)) with 0.
  change (bv_unsigned (Z_to_bv 3 0)) with 0.
  cbn iota.
  rewrite <- rvc_addi4spn_offset_encoding.
  assert (Hoff : bv_unsigned (rvc_addi4spn_offset raw) <> 0).
  { unfold rvc_addi4spn_offset.
    rewrite bv_concat_unsigned by reflexivity.
    change (bv_unsigned (Z_to_bv 2 0)) with 0.
    rewrite Z.lor_0_r, Z.shiftl_mul_pow2 by lia.
    intro Hz. apply Hnz. apply bv_eq.
    change (bv_unsigned (rvc_addi4spn_imm8 raw) = 0).
    change (bv_unsigned (rvc_addi4spn_imm8 raw) * 4 = 0) in Hz.
    lia. }
  rewrite (bool_decide_eq_false_2 _ Hoff).
  reflexivity.
Qed.

Lemma c_addi4spn_base rd imm :
  Sail.execute (ST.C_ADDI4SPN (ST.Cregidx rd, imm)) =
    ST.returnM (ST.ExecuteAs (sail_base_alu
      (BaseImm ST.ADDI (bv_zero_extend 12 (bv_concat 10 imm (Z_to_bv 2 0))) rvc_x2)
      (rvc_reg rd))).
Proof.
  cbn [Sail.execute].
  unfold Sail.execute_C_ADDI4SPN.
  rewrite sail_creg2reg_rvc_reg.
  reflexivity.
Qed.

Lemma c_addi4spn_extend_offset (offset : bv 10) :
  sext64 (bv_zero_extend 12 offset) = zext64 offset.
Proof.
  pose proof (bv_unsigned_in_range 10 offset) as Hoffset.
  change (0 <= bv_unsigned offset < 1024) in Hoffset.
  apply bv_eq. unfold sext64, zext64.
  rewrite bv_sign_extend_unsigned, bv_zero_extend_signed.
  rewrite bv_zero_extend_unsigned by lia.
  rewrite bv_swrap_small by (change (-2048 <= bv_unsigned offset < 2048); lia).
  apply bv_wrap_small.
  change (0 <= bv_unsigned offset < 18446744073709551616). lia.
Qed.

Theorem c_addi4spn_decode_execute_agrees fallback h s raw :
  R_xregs h s ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 raw = Z_to_bv 2 0 ->
  bv_extract 13 3 raw = Z_to_bv 3 0 ->
  rvc_addi4spn_imm8 raw <> Z_to_bv 8 0 ->
  let rd := rvc_reg (bv_extract 2 3 raw) in
  let offset := zext64 (rvc_addi4spn_offset raw) in
  let value := eval_alu64 AluADD (read_xreg h rvc_x2) offset in
  decode16 raw = Some (I_OpImm AluADD rd rvc_x2 offset) /\
  exists tr,
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.ext_decode_compressed raw) execute_compressed_integer)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd value) tr /\
    R_xregs (write_xreg h rd value) (sail_xwrite s rd value).
Proof.
  intros Hx Hc Hq Hf Hnz rd offset value.
  split; [now apply vm_decode_c_addi4spn_offset|].
  destruct (sail_decode_c_addi4spn_runs fallback s raw Hc Hq Hf Hnz) as [td Hd].
  pose (body := BaseImm ST.ADDI (bv_zero_extend 12 (rvc_addi4spn_offset raw)) rvc_x2).
  destruct (execute_base_alu_body fallback body h s rd Hx) as [te He].
  assert (Hv : base_alu_value body h = value).
  { unfold body, value, offset. cbn [base_alu_value].
    now rewrite c_addi4spn_extend_offset. }
  exists (td ++ te)%list. split; [|now apply R_xregs_write].
  eapply sail_run_bind; [exact Hd|].
  unfold execute_compressed_integer.
  rewrite c_addi4spn_base. rewrite <- Hv. exact He.
Qed.

(* Symbolic Sail compressed decode for C.ADDI16SP.  The immediate layout is
   shared with the RocqVM decoder, with the low four zero bits omitted in the
   Sail constructor. *)
Definition rvc_addi16sp_imm6 (h : word16) : bv 6 :=
  bv_concat 6
    (bv_concat 5
      (bv_concat 4
        (bv_concat 3 (bv_extract 12 1 h) (bv_extract 3 2 h))
        (bv_extract 5 1 h))
      (bv_extract 2 1 h))
    (bv_extract 6 1 h).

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

(* These pure arms and the C.NOP Zca test precede the C.ADDI16SP arm
   in quadrant 01. The caller rewrites the instruction's guard fields. *)
Local Ltac run_before_addi16sp Hn :=
  repeat reduce_word_test;
  rewrite !Bool.andb_false_r, !Bool.andb_true_r;
  cbn beta iota zeta;
  run_return;
  eapply sail_run_bind; [exact Hn|cbn beta iota zeta];
  repeat run_return.

Theorem sail_decode_c_addi16sp_runs fallback s h :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 3 ->
  bv_extract 7 5 h = rvc_x2 ->
  bv_unsigned (rvc_addi16sp_imm6 h) <> 0 ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (ST.C_ADDI16SP (rvc_addi16sp_imm6 h)) s tr.
Proof.
  intros Hc Hq Hf Hrd Hnz.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hn].
  destruct (sail_run_and_boolM_zca_right fallback s Hc) as [tz Hz].
  unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  cbn beta zeta. eexists.
  assert (Hs_q : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 1)
    by now rewrite sail_half_low2.
  assert (Hs_f : @subrange_vec_dec 16 h 15 13 = Z_to_bv 3 3)
    by now rewrite sail_half_funct3.
  rewrite Hs_q, Hs_f.
  run_before_addi16sp Hn.
  rewrite addi16sp_imm6_slice.
  assert (Hsrd : @subrange_vec_dec 16 h 11 7 = rvc_x2)
    by now rewrite sail_half_rd.
  rewrite Hsrd.
  assert (Hnz_test : @neq_vec 6 (rvc_addi16sp_imm6 h) ('b"000000") = true).
  { unfold neq_vec. apply Bool.negb_true_iff, eq_vec_false_iff. intro Heq.
    apply Hnz. now rewrite Heq. }
  eapply sail_run_bind.
  - eapply sail_run_bind.
    + lazymatch goal with
      | |- sail_run _ (ST.Defs.and_boolM (ST.returnM ?test) _) _ _ _ _ =>
        replace test with true by (symmetry; exact Hnz_test)
      end.
      exact Hz.
    + cbn beta. apply SailRunRet.
  - cbn beta iota zeta.
    repeat (eapply sail_run_bind; [apply SailRunRet|cbn beta iota zeta]).
    apply SailRunRet.
Qed.

Lemma sail_nested_zca_rejects fallback s test :
  sail_misa_c_enabled s ->
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.and_boolM
      (ST.Defs.and_boolM (ST.returnM test) (Sail.currentlyEnabled ST.Ext_Zca))
      (ST.returnM false)) s false s tr.
Proof.
  intro Hc. destruct test.
  - destruct (sail_run_and_boolM_zca_right fallback s Hc) as [tr Hz].
    exists (tr ++ [])%list.
    unfold ST.Defs.and_boolM at 1.
    eapply sail_run_bind; [exact Hz|apply SailRunRet].
  - exists []. constructor.
Qed.

Theorem sail_decode_c_lui_runs fallback s h rd :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 3 ->
  bv_extract 7 5 h = rd ->
  bv_unsigned rd <> 2 ->
  bv_unsigned (rvc_imm6 h) <> 0 ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (ST.C_LUI (rvc_imm6 h, ST.Regidx rd)) s tr.
Proof.
  intros Hc Hq Hf Hrd Hrd2 Himm.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hn].
  destruct (sail_run_and_boolM_zca_right fallback s Hc) as [tz Hz].
  destruct (sail_nested_zca_rejects fallback s
    (@neq_vec 6 (rvc_addi16sp_imm6 h) ('b"000000")) Hc) as [tx Hx].
  unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  cbn beta zeta. eexists.
  assert (Hs_q : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 1)
    by now rewrite sail_half_low2.
  assert (Hs_f : @subrange_vec_dec 16 h 15 13 = Z_to_bv 3 3)
    by now rewrite sail_half_funct3.
  rewrite Hs_q, Hs_f.
  run_before_addi16sp Hn.
  assert (Hsrd : @subrange_vec_dec 16 h 11 7 = rd) by now rewrite sail_half_rd.
  rewrite Hsrd.
  assert (Htest : @eq_vec 5 rd ('b"00010") = false).
  { apply eq_vec_false_iff. intro Heq. apply Hrd2. now rewrite Heq. }
  rewrite addi16sp_imm6_slice.
  lazymatch goal with
  | |- sail_run _ (ST.Defs.bind (ST.Defs.and_boolM (ST.Defs.and_boolM (ST.returnM ?test) _)
      (ST.returnM ?guard)) _) _ _ _ _ =>
    replace guard with false by (symmetry; exact Htest);
    eapply sail_run_bind; [exact Hx|cbn beta iota zeta]
  end.
  assert (Hmatch : Sail.encdec_reg_backwards_matches rd = true) by reflexivity.
  rewrite Hmatch. cbn iota.
  rewrite reg_decoding_id.
  eapply sail_run_bind.
  - eapply sail_run_bind; [apply SailRunRet|cbn beta].
    assert (Hsp : ST.Regidx rd <> Sail.sp).
    { intro Heq. inversion Heq as [Hb]. apply Hrd2. now rewrite Hb. }
    assert (Hreg : Instances.generic_neq (ST.Regidx rd) Sail.sp = true).
    { unfold Instances.generic_neq, Instances.generic_eq.
      apply Bool.negb_true_iff, bool_decide_eq_false_2. exact Hsp. }
    rewrite Hreg.
    rewrite sail_half_imm_bit, sail_half_imm_low.
    change (@concat_vec 1 5 (bv_extract 12 1 h) (bv_extract 2 5 h)) with (rvc_imm6 h).
    assert (Himm_test : @neq_vec 6 (rvc_imm6 h) ('b"000000") = true).
    { unfold neq_vec. apply Bool.negb_true_iff, eq_vec_false_iff. intro Heq.
      apply Himm. now rewrite Heq. }
    eapply sail_run_bind.
    + unfold ST.Defs.and_boolM at 1.
      eapply sail_run_bind; [apply SailRunRet|cbn beta iota zeta].
      lazymatch goal with
      | |- sail_run _ (ST.Defs.and_boolM (ST.returnM ?test) _) _ _ _ _ =>
        replace test with true by (symmetry; exact Himm_test)
      end.
      exact Hz.
    + cbn beta iota zeta. apply SailRunRet.
  - cbn beta iota zeta. apply SailRunRet.
Qed.

Local Lemma rvc_slice_11_10 (h : word16) :
  @subrange_vec_dec 16 h 11 10 = bv_extract 10 2 h.
Proof. solve_half_slice. Qed.

Local Lemma rvc_slice_9_7 (h : word16) :
  @subrange_vec_dec 16 h 9 7 = bv_extract 7 3 h.
Proof. solve_half_slice. Qed.

Local Theorem sail_decode_c_imm_alu_runs fallback s h subop :
  subop = 0 \/ subop = 1 \/ subop = 2 ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 4 ->
  bv_extract 10 2 h = Z_to_bv 2 subop ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (let args := (rvc_imm6 h, ST.Cregidx (bv_extract 7 3 h)) in
       match subop with 0 => ST.C_SRLI args | 1 => ST.C_SRAI args | _ => ST.C_ANDI args end)
    s tr.
Proof.
  intros Hcase Hc Hq Hf Hsub.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hn].
  destruct (sail_run_and_boolM_zca_right fallback s Hc) as [tz Hz].
  destruct (sail_zca_check_runs fallback s Hc) as [td Hd].
  destruct (sail_nested_zca_rejects fallback s
    (@neq_vec 6 (rvc_addi16sp_imm6 h) ('b"000000")) Hc) as [tx Hx].
  unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  cbn beta zeta.
  assert (Hs_q : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 1)
    by now rewrite sail_half_low2.
  assert (Hs_f : @subrange_vec_dec 16 h 15 13 = Z_to_bv 3 4)
    by now rewrite sail_half_funct3.
  assert (Hs_sub : @subrange_vec_dec 16 h 11 10 = Z_to_bv 2 subop)
    by now rewrite rvc_slice_11_10.
  destruct Hcase as [-> | [-> | ->]].
  all: eexists; rewrite Hs_q, Hs_f, Hs_sub.
  all: run_before_addi16sp Hn.
  all: rewrite addi16sp_imm6_slice.
  all: lazymatch goal with
  | |- sail_run _ (ST.Defs.bind (ST.Defs.and_boolM (ST.Defs.and_boolM (ST.returnM ?test) _)
      (ST.returnM ?guard)) _) _ _ _ _ =>
    replace guard with false by reflexivity;
    eapply sail_run_bind; [exact Hx|cbn beta iota zeta]
  end.
  all: repeat (eapply sail_run_bind; [apply SailRunRet|cbn beta iota zeta]).
  all: assert (Hmatch : Sail.encdec_creg_backwards_matches
    (@subrange_vec_dec 16 h 9 7) = true) by reflexivity.
  all: rewrite Hmatch. cbn iota.
  all: eapply sail_run_bind;
    [ eapply sail_run_bind; [first [exact Hz | exact Hd] | cbn beta iota zeta];
      rewrite rvc_slice_9_7, sail_half_imm_bit, sail_half_imm_low;
      apply SailRunRet
    | cbn beta iota zeta; apply SailRunRet ].
Qed.

Corollary sail_decode_c_srli_runs fallback s h :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 4 ->
  bv_extract 10 2 h = Z_to_bv 2 0 ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (ST.C_SRLI (rvc_imm6 h, ST.Cregidx (bv_extract 7 3 h))) s tr.
Proof.
  apply (sail_decode_c_imm_alu_runs fallback s h 0). auto.
Qed.

Corollary sail_decode_c_srai_runs fallback s h :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 4 ->
  bv_extract 10 2 h = Z_to_bv 2 1 ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (ST.C_SRAI (rvc_imm6 h, ST.Cregidx (bv_extract 7 3 h))) s tr.
Proof.
  apply (sail_decode_c_imm_alu_runs fallback s h 1). auto.
Qed.

Corollary sail_decode_c_andi_runs fallback s h :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 4 ->
  bv_extract 10 2 h = Z_to_bv 2 2 ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (ST.C_ANDI (rvc_imm6 h, ST.Cregidx (bv_extract 7 3 h))) s tr.
Proof.
  apply (sail_decode_c_imm_alu_runs fallback s h 2). auto.
Qed.

Local Lemma rvc_slice_15_10 (h : word16) :
  @subrange_vec_dec 16 h 15 10 = bv_extract 10 6 h.
Proof. solve_half_slice. Qed.

Local Lemma rvc_slice_6_5 (h : word16) :
  @subrange_vec_dec 16 h 6 5 = bv_extract 5 2 h.
Proof. solve_half_slice. Qed.

Local Lemma rvc_slice_4_2 (h : word16) :
  @subrange_vec_dec 16 h 4 2 = bv_extract 2 3 h.
Proof. solve_half_slice. Qed.

Theorem sail_decode_c_reg_alu_runs fallback s h subop :
  subop = 0 \/ subop = 1 \/ subop = 2 \/ subop = 3 ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 4 ->
  bv_extract 10 2 h = Z_to_bv 2 3 ->
  bv_extract 10 6 h = Z_to_bv 6 35 ->
  bv_extract 5 2 h = Z_to_bv 2 subop ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (let args := (ST.Cregidx (bv_extract 7 3 h), ST.Cregidx (bv_extract 2 3 h)) in
       match subop with
       | 0 => ST.C_SUB args | 1 => ST.C_XOR args | 2 => ST.C_OR args | _ => ST.C_AND args
       end) s tr.
Proof.
  intros Hcase Hc Hq Hf Hsub Htop Hfun.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hn].
  destruct (sail_zca_check_runs fallback s Hc) as [td Hd].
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
  assert (Hs_top : @subrange_vec_dec 16 h 15 10 = Z_to_bv 6 35)
    by now rewrite rvc_slice_15_10.
  assert (Hs_fun : @subrange_vec_dec 16 h 6 5 = Z_to_bv 2 subop)
    by now rewrite rvc_slice_6_5.
  destruct Hcase as [-> | [-> | [-> | ->]]].
  all: eexists; rewrite Hs_q, Hs_f, Hs_sub, Hs_top, Hs_fun.
  all: run_before_addi16sp Hn.
  all: rewrite addi16sp_imm6_slice.
  all: lazymatch goal with
  | |- sail_run _ (ST.Defs.bind (ST.Defs.and_boolM (ST.Defs.and_boolM (ST.returnM ?test) _)
      (ST.returnM ?guard)) _) _ _ _ _ =>
    replace guard with false by reflexivity;
    eapply sail_run_bind; [exact Hx|cbn beta iota zeta]
  end.
  all: repeat (eapply sail_run_bind; [apply SailRunRet|cbn beta iota zeta]).
  all: assert (Hr1 : Sail.encdec_creg_backwards_matches
    (@subrange_vec_dec 16 h 9 7) = true) by reflexivity.
  all: assert (Hr2 : Sail.encdec_creg_backwards_matches
    (@subrange_vec_dec 16 h 4 2) = true) by reflexivity.
  all: rewrite ?Hr1, ?Hr2; cbn beta iota zeta.
  all: eapply sail_run_bind;
    [ eapply sail_run_bind; [exact Hd|cbn beta iota zeta];
      rewrite rvc_slice_9_7, rvc_slice_4_2; apply SailRunRet
    | cbn beta iota zeta; apply SailRunRet ].
Qed.

Local Lemma ntl_disabled :
  Sail.currentlyEnabled ST.Ext_Zihintntl = ST.returnM false.
Proof. reflexivity. Qed.

Local Lemma skip_ntl (r : mword 5) (opcode : bool) :
  (if Sail.encdec_ntl_backwards_matches r && opcode then
     ST.Defs.bind (Sail.encdec_ntl_backwards r) (fun op =>
       ST.Defs.bind (ST.Defs.and_boolM
         (Sail.currentlyEnabled ST.Ext_Zihintntl)
         (Sail.currentlyEnabled ST.Ext_Zca))
         (fun enabled => ST.returnM (if enabled then Some (ST.C_NTL op) else None)))
   else ST.returnM None) = ST.returnM None.
Proof.
  unfold Sail.encdec_ntl_backwards_matches, Sail.encdec_ntl_backwards.
  destruct opcode;
    repeat match goal with
    | |- context [@eq_vec 5 r ?v] => destruct (@eq_vec 5 r v)
    end;
    rewrite ?ntl_disabled; reflexivity.
Qed.

Local Ltac run_q2_prefix Hn Hx :=
  repeat reduce_word_test;
  rewrite !Bool.andb_false_r, !Bool.andb_true_r;
  cbn beta iota zeta;
  rewrite skip_ntl;
  repeat first [run_return | eapply sail_run_bind; [exact Hn|cbn beta iota zeta]];
  rewrite addi16sp_imm6_slice;
  eapply sail_run_bind; [exact Hx|cbn beta iota zeta];
  repeat first [run_return | eapply sail_run_bind; [exact Hn|cbn beta iota zeta]].

Theorem sail_decode_c_slli_runs fallback s h :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 2 ->
  bv_extract 13 3 h = Z_to_bv 3 0 ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (ST.C_SLLI (rvc_imm6 h, ST.Regidx (bv_extract 7 5 h))) s tr.
Proof.
  intros Hc Hq Hf.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hn].
  destruct (sail_run_and_boolM_zca_right fallback s Hc) as [tz Hz].
  destruct (sail_nested_zca_rejects fallback s
    (@neq_vec 6 (rvc_addi16sp_imm6 h) ('b"000000")) Hc) as [tx Hx].
  unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  cbn beta zeta. eexists.
  assert (Hs_q : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 2)
    by now rewrite sail_half_low2.
  assert (Hs_f : @subrange_vec_dec 16 h 15 13 = Z_to_bv 3 0)
    by now rewrite sail_half_funct3.
  rewrite Hs_q, Hs_f.
  run_q2_prefix Hn Hx.
  assert (Hr : Sail.encdec_reg_backwards_matches
    (@subrange_vec_dec 16 h 11 7) = true) by reflexivity.
  rewrite Hr. cbn iota.
  rewrite sail_half_rd, reg_decoding_id.
  eapply sail_run_bind.
  - run_return.
    eapply sail_run_bind; [exact Hz|cbn beta iota zeta].
    rewrite sail_half_imm_bit, sail_half_imm_low.
    apply SailRunRet.
  - cbn beta iota zeta. apply SailRunRet.
Qed.

Local Lemma rvc_slice_15_12 (h : word16) :
  @subrange_vec_dec 16 h 15 12 = bv_extract 12 4 h.
Proof. solve_half_slice. Qed.

Local Lemma rvc_slice_6_0 (h : word16) :
  @subrange_vec_dec 16 h 6 0 = bv_extract 0 7 h.
Proof. solve_half_slice. Qed.

Local Lemma rvc_extract_rs2_from_low7 (h : word16) :
  bv_extract 2 5 (bv_extract 0 7 h) = bv_extract 2 5 h.
Proof.
  apply bv_eq. rewrite !bv_extract_unsigned, Z.shiftr_0_r.
  apply Z.bits_inj_iff'. intros i Hi.
  rewrite !bv_wrap_spec by lia.
  destruct (Z_lt_ge_dec i 5) as [Hlo|Hhi].
  - rewrite bool_decide_eq_true_2 by (change (i < 5); lia).
    cbn [andb]. rewrite !Z.shiftr_spec by lia.
    rewrite bv_wrap_spec by lia.
    rewrite bool_decide_eq_true_2 by (change (i + 2 < 7); lia).
    reflexivity.
  - rewrite bool_decide_eq_false_2 by (change (~ i < 5); lia).
    reflexivity.
Qed.

Local Theorem sail_decode_c_mv_add_runs fallback s h opcode :
  opcode = 8 \/ opcode = 9 ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 2 ->
  bv_extract 13 3 h = Z_to_bv 3 4 ->
  bv_extract 12 4 h = Z_to_bv 4 opcode ->
  bv_unsigned (bv_extract 2 5 h) <> 0 ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (let args := (ST.Regidx (bv_extract 7 5 h), ST.Regidx (bv_extract 2 5 h)) in
       if Z.eqb opcode 8 then ST.C_MV args else ST.C_ADD args) s tr.
Proof.
  intros Hop Hc Hq Hf Htop Hrs.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hn].
  destruct (sail_run_and_boolM_zca_right fallback s Hc) as [tz Hz].
  destruct (sail_nested_zca_rejects fallback s
    (@neq_vec 6 (rvc_addi16sp_imm6 h) ('b"000000")) Hc) as [tx Hx].
  assert (Hs_q : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 2)
    by now rewrite sail_half_low2.
  assert (Hs_f : @subrange_vec_dec 16 h 15 13 = Z_to_bv 3 4)
    by now rewrite sail_half_funct3.
  assert (Hs_top : @subrange_vec_dec 16 h 15 12 = Z_to_bv 4 opcode)
    by now rewrite rvc_slice_15_12.
  assert (Hbranch : @eq_vec 7 (@subrange_vec_dec 16 h 6 0) ('b"0000010") = false).
  { apply eq_vec_false_iff. rewrite rvc_slice_6_0. intro Heq.
    apply (f_equal (@bv_extract 7 2 5)) in Heq.
    rewrite rvc_extract_rs2_from_low7 in Heq.
    exact (Hrs (f_equal (@bv_unsigned 5) Heq)). }
  assert (Hbreak : @eq_vec 16 h (Ox"9002") = false).
  { apply eq_vec_false_iff. intro Heq.
    exact (Hrs (f_equal (fun raw : word16 => bv_unsigned (bv_extract 2 5 raw)) Heq)). }
  unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  cbn beta zeta.
  destruct Hop as [-> | ->].
  all: eexists; rewrite Hs_q, Hs_f, Hs_top, ?Hbranch, ?Hbreak.
  all: run_q2_prefix Hn Hx.
  all: lazymatch goal with
  | |- sail_run _ (ST.Defs.bind (if ?guard then _ else _) _) _ _ _ _ =>
    replace guard with false by
      (change (false = Sail.encdec_reg_backwards_matches
        (@subrange_vec_dec 16 h 11 7) && (true &&
          @eq_vec 7 (@subrange_vec_dec 16 h 6 0) ('b"0000010")));
       now rewrite Hbranch, Bool.andb_false_r)
  end.
  all: cbn iota; repeat first [run_return | eapply sail_run_bind; [exact Hn|cbn beta iota zeta]].
  all: assert (Hr1 : Sail.encdec_reg_backwards_matches
    (@subrange_vec_dec 16 h 11 7) = true) by reflexivity.
  all: assert (Hr2 : Sail.encdec_reg_backwards_matches
    (@subrange_vec_dec 16 h 6 2) = true) by reflexivity.
  all: rewrite ?Hr1, ?Hr2; cbn beta iota zeta.
  all: rewrite sail_half_rd, sail_half_imm_low, !reg_decoding_id.
  all: assert (Hnonzero : ST.Regidx (bv_extract 2 5 h) <> Sail.zreg)
    by (intro Heq; inversion Heq as [Hb]; exact (Hrs Hb)).
  all: assert (Hneq : Instances.generic_neq
    (ST.Regidx (bv_extract 2 5 h)) Sail.zreg = true)
    by (unfold Instances.generic_neq, Instances.generic_eq;
        apply Bool.negb_true_iff, bool_decide_eq_false_2; exact Hnonzero).
  all: eapply sail_run_bind;
    [ do 2 run_return;
      eapply sail_run_bind;
      [ lazymatch goal with
        | |- sail_run _ (ST.Defs.and_boolM (ST.returnM ?test) _) _ _ _ _ =>
          replace test with true by (symmetry; exact Hneq)
        end; exact Hz
      | cbn beta iota zeta; apply SailRunRet ]
    | cbn beta iota zeta; apply SailRunRet ].
Qed.

Corollary sail_decode_c_mv_runs fallback s h :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 2 ->
  bv_extract 13 3 h = Z_to_bv 3 4 ->
  bv_extract 12 4 h = Z_to_bv 4 8 ->
  bv_unsigned (bv_extract 2 5 h) <> 0 ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (ST.C_MV (ST.Regidx (bv_extract 7 5 h), ST.Regidx (bv_extract 2 5 h))) s tr.
Proof.
  apply (sail_decode_c_mv_add_runs fallback s h 8). auto.
Qed.

Corollary sail_decode_c_add_runs fallback s h :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 2 ->
  bv_extract 13 3 h = Z_to_bv 3 4 ->
  bv_extract 12 4 h = Z_to_bv 4 9 ->
  bv_unsigned (bv_extract 2 5 h) <> 0 ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (ST.C_ADD (ST.Regidx (bv_extract 7 5 h), ST.Regidx (bv_extract 2 5 h))) s tr.
Proof.
  apply (sail_decode_c_mv_add_runs fallback s h 9). auto.
Qed.

Lemma rvc_bit12_of_opcode (h : word16) :
  bv_bit h 12 = bv_bit (bv_extract 12 4 h) 0.
Proof.
  unfold bv_bit. rewrite bv_extract_unsigned, bv_wrap_spec by discriminate || lia.
  rewrite bool_decide_eq_true_2 by reflexivity.
  cbn [andb]. rewrite Z.shiftr_spec by discriminate || lia.
  reflexivity.
Qed.

Lemma sail_compressed_decode_body fallback s h ins s' :
  (exists td, sail_run (with_registers fallback)
    (Sail.ext_decode_compressed h) s ins s td) ->
  (exists te, sail_run (with_registers fallback)
    (execute_compressed_integer ins) s Sail.RETIRE_SUCCESS s' te) ->
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.ext_decode_compressed h) execute_compressed_integer)
    s Sail.RETIRE_SUCCESS s' tr.
Proof.
  intros [td Hd] [te He].
  exists (td ++ te)%list. eapply sail_run_bind; eassumption.
Qed.

Theorem c_li_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (half : word16) r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  sail_misa_c_enabled s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let pc := hart_pc h in
  ram_half ram pc = half ->
  bv_extract 0 2 half = Z_to_bv 2 1 ->
  bv_extract 13 3 half = Z_to_bv 3 2 ->
  bv_bit pc 0 = false ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  range_contains base size pc W2 = true ->
  let s0 := sample_retirement_state (quiescent_irq_state s) in
  range_contains base size (sail_pc s0) W4 = true ->
  Z.rem (bv_unsigned (sail_pc s0)) 4 = 0 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned (sail_pc s0) + 4 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned (sail_pc s0) + 4 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s0 = None ->
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s0)
    (ST.Physaddr (sail_pc s0)) 4 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s0) i) =
    Z_to_bv 2 0) ->
  exists ic s' tr,
    let rd := bv_extract 7 5 half in
    let body := BaseImm ST.ADDI (@Sail.sign_extend' 6 12 (rvc_imm6 half)) rvc_x0 in
    let h' := retire_base_alu h body rd (hart_tlb h) ic 2 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      [ram_read_txn ram RFetch (hart_pc h, W2)] h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hw Hint Hc Hpriv pc Hhalf Hq Hf.
  pose (rd := bv_extract 7 5 half).
  pose (body := BaseImm ST.ADDI (@Sail.sign_extend' 6 12 (rvc_imm6 half)) rvc_x0).
  assert (Hcomp : is_compressed half = true).
  { unfold is_compressed. now rewrite Hq. }
  assert (Hvm : decode16 half = Some (vm_base_alu body rd)).
  { unfold body, rd. cbn [vm_base_alu]. rewrite <- sext64_sign_extend12.
    now apply vm_decode_c_li. }
  exact (@rvc_alu_bare_quiescent_macro_full H cfg irqs mtime h s
    base size ram step_no exit_wait half (ST.C_LI (rvc_imm6 half, ST.Regidx rd)) (RvcBaseALU body) rd r
    Hinit Hirq Hempty Hw Hint Hc Hpriv Hhalf Hcomp Hvm
    (fun sd Hcd => sail_decode_c_li_runs reject_effects sd half Hcd Hq Hf) eq_refl).
Qed.

Theorem c_li_bare_quiescent_macro_full_halfword `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (half : word16) r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  sail_misa_c_enabled s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let pc := hart_pc h in
  ram_half ram pc = half ->
  bv_extract 0 2 half = Z_to_bv 2 1 ->
  bv_extract 13 3 half = Z_to_bv 3 2 ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  let s0 := sample_retirement_state (quiescent_irq_state s) in
  range_contains base size (sail_pc s0) W2 = true ->
  Z.rem (bv_unsigned (sail_pc s0)) 4 = 2 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned (sail_pc s0) + 2 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned (sail_pc s0) + 2 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s0 = None ->
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s0)
    (ST.Physaddr pc) 2 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s0) i) =
    Z_to_bv 2 0) ->
  exists ic s' tr,
    let rd := bv_extract 7 5 half in
    let body := BaseImm ST.ADDI (@Sail.sign_extend' 6 12 (rvc_imm6 half)) rvc_x0 in
    let h' := retire_base_alu h body rd (hart_tlb h) ic 2 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      [ram_read_txn ram RFetch (hart_pc h, W2)] h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hw Hint Hc Hpriv pc Hhalf Hq Hf.
  pose (rd := bv_extract 7 5 half).
  pose (body := BaseImm ST.ADDI (@Sail.sign_extend' 6 12 (rvc_imm6 half)) rvc_x0).
  assert (Hcomp : is_compressed half = true).
  { unfold is_compressed. now rewrite Hq. }
  assert (Hvm : decode16 half = Some (vm_base_alu body rd)).
  { unfold body, rd. cbn [vm_base_alu]. rewrite <- sext64_sign_extend12.
    now apply vm_decode_c_li. }
  exact (@rvc_alu_bare_quiescent_macro_full_halfword H cfg irqs mtime h s
    base size ram step_no exit_wait half (ST.C_LI (rvc_imm6 half, ST.Regidx rd)) (RvcBaseALU body) rd r
    Hinit Hirq Hempty Hw Hint Hc Hpriv Hhalf Hcomp Hvm
    (fun sd Hcd => sail_decode_c_li_runs reject_effects sd half Hcd Hq Hf) eq_refl).
Qed.

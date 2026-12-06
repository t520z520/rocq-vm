(** * RV64 compressed control-flow decode (C.J, C.BEQZ, C.BNEZ) *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode Hart IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge PCBridge ClockBridge
  SailWordOps Bitfield JumpAlignment RvcDecode ExecEquiv_Branch ExecEquiv_Jump SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessPmaRangeComposition SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Definition rvc_jump_imm11 (raw : word16) : bv 11 :=
  bv_concat 11 (bv_extract 12 1 raw)
    (bv_concat 10 (bv_extract 8 1 raw)
      (bv_concat 9 (bv_extract 9 2 raw)
        (bv_concat 7 (bv_extract 6 1 raw)
          (bv_concat 6 (bv_extract 7 1 raw)
            (bv_concat 5 (bv_extract 2 1 raw)
              (bv_concat 4 (bv_extract 11 1 raw) (bv_extract 3 3 raw))))))).

Definition rvc_jump_delta (raw : word16) : bv 12 :=
  bv_concat 12 (bv_extract 12 1 raw)
    (bv_concat 11 (bv_extract 8 1 raw)
      (bv_concat 10 (bv_extract 9 2 raw)
        (bv_concat 8 (bv_extract 6 1 raw)
          (bv_concat 7 (bv_extract 7 1 raw)
            (bv_concat 6 (bv_extract 2 1 raw)
              (bv_concat 5 (bv_extract 11 1 raw)
                (bv_concat 4 (bv_extract 3 3 raw) (Z_to_bv 1 0)))))))).

Definition rvc_branch_imm8 (raw : word16) : bv 8 :=
  bv_concat 8 (bv_extract 12 1 raw)
    (bv_concat 7 (bv_extract 5 2 raw)
      (bv_concat 5 (bv_extract 2 1 raw)
        (bv_concat 4 (bv_extract 10 2 raw) (bv_extract 3 2 raw)))).

Definition rvc_branch_delta (raw : word16) : bv 9 :=
  bv_concat 9 (bv_extract 12 1 raw)
    (bv_concat 8 (bv_extract 5 2 raw)
      (bv_concat 6 (bv_extract 2 1 raw)
        (bv_concat 5 (bv_extract 10 2 raw)
          (bv_concat 3 (bv_extract 3 2 raw) (Z_to_bv 1 0))))).

Lemma rvc_jump_delta_concat raw :
  @concat_vec 11 1 (rvc_jump_imm11 raw) ('b"0") = rvc_jump_delta raw.
Proof.
  unfold rvc_jump_imm11, rvc_jump_delta, concat_vec.
  apply bv_eq.
  change (bv_unsigned (bv_concat (11 + 1)
    (bv_concat (1 + 10) (bv_extract 12 1 raw)
      (bv_concat (1 + 9) (bv_extract 8 1 raw)
        (bv_concat (2 + 7) (bv_extract 9 2 raw)
          (bv_concat (1 + 6) (bv_extract 6 1 raw)
            (bv_concat (1 + 5) (bv_extract 7 1 raw)
              (bv_concat (1 + 4) (bv_extract 2 1 raw)
                (bv_concat (1 + 3) (bv_extract 11 1 raw) (bv_extract 3 3 raw))))))))
    ('b"0")) =
  bv_unsigned (bv_concat (1 + 11) (bv_extract 12 1 raw)
    (bv_concat (1 + 10) (bv_extract 8 1 raw)
      (bv_concat (2 + 8) (bv_extract 9 2 raw)
        (bv_concat (1 + 7) (bv_extract 6 1 raw)
          (bv_concat (1 + 6) (bv_extract 7 1 raw)
            (bv_concat (1 + 5) (bv_extract 2 1 raw)
              (bv_concat (1 + 4) (bv_extract 11 1 raw)
                (bv_concat (3 + 1) (bv_extract 3 3 raw) (Z_to_bv 1 0)))))))))).
  rewrite !concat_unsigned_add.
  change (bv_unsigned ('b"0" : mword 1)) with 0.
  change (bv_unsigned (Z_to_bv 1 0)) with 0.
  cbn; lia.
Qed.

Lemma rvc_branch_delta_concat raw :
  @concat_vec 8 1 (rvc_branch_imm8 raw) ('b"0") = rvc_branch_delta raw.
Proof.
  unfold rvc_branch_imm8, rvc_branch_delta, concat_vec.
  apply bv_eq.
  change (bv_unsigned (bv_concat (8 + 1)
    (bv_concat (1 + 7) (bv_extract 12 1 raw)
      (bv_concat (2 + 5) (bv_extract 5 2 raw)
        (bv_concat (1 + 4) (bv_extract 2 1 raw)
          (bv_concat (2 + 2) (bv_extract 10 2 raw) (bv_extract 3 2 raw)))))
    ('b"0")) =
  bv_unsigned (bv_concat (1 + 8) (bv_extract 12 1 raw)
    (bv_concat (2 + 6) (bv_extract 5 2 raw)
      (bv_concat (1 + 5) (bv_extract 2 1 raw)
        (bv_concat (2 + 3) (bv_extract 10 2 raw)
          (bv_concat (2 + 1) (bv_extract 3 2 raw) (Z_to_bv 1 0))))))).
  rewrite !concat_unsigned_add.
  change (bv_unsigned ('b"0" : mword 1)) with 0.
  change (bv_unsigned (Z_to_bv 1 0)) with 0.
  cbn; lia.
Qed.

Lemma source_rvc_jump_decode raw :
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 5 ->
  decode16 raw = Some (I_JAL rvc_x0 (sext64 (rvc_jump_delta raw))).
Proof.
  intros Hop Hfunct. unfold decode16. cbn beta zeta. rewrite Hop, Hfunct. reflexivity.
Qed.

Lemma source_rvc_zero_branch_decode raw (neq : bool) :
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 (if neq then 7 else 6) ->
  decode16 raw = Some (I_Branch (if neq then BrNE else BrEQ)
    (rvc_reg (bv_extract 7 3 raw)) rvc_x0 (sext64 (rvc_branch_delta raw))).
Proof.
  intros Hop Hfunct. unfold decode16. cbn beta zeta.
  destruct neq; rewrite Hop, Hfunct; reflexivity.
Qed.

Lemma sail_rvc_jump_redirect (imm : bv 11) :
  Sail.execute (ST.C_J imm) =
  ST.returnM (ST.ExecuteAs (ST.JAL
    (@Sail.sign_extend' 12 21 (@concat_vec 11 1 imm ('b"0")), Sail.zreg))).
Proof. reflexivity. Qed.

Lemma sail_rvc_zero_branch_redirect (imm : bv 8) rs (neq : bool) :
  Sail.execute (if neq then ST.C_BNEZ (imm, rs) else ST.C_BEQZ (imm, rs)) =
  ST.returnM (ST.ExecuteAs (ST.BTYPE
    (@Sail.sign_extend' 9 13 (@concat_vec 8 1 imm ('b"0")), Sail.zreg,
      Sail.creg2reg_idx rs, if neq then ST.BNE else ST.BEQ))).
Proof. destruct neq; reflexivity. Qed.

Lemma sail_creg2reg_idx_eq (r : bv 3) :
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

Local Ltac solve_half_slice :=
  unfold subrange_vec_dec;
  rewrite autocast_refl;
  unfold to_word_idx;
  rewrite MachineWord.cast_idx_refl;
  reflexivity.

Local Lemma creg_decoding_id (r : bv 3) :
  Sail.encdec_creg_backwards r = ST.Cregidx r.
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

Local Lemma subrange_15_10_funct3_neq (h : mword 16) n (pat : mword 6) :
  bv_extract 13 3 h = Z_to_bv 3 n ->
  @eq_vec 3 (Z_to_bv 3 n) (bv_extract 3 3 pat) = false ->
  eq_vec (subrange_vec_dec h 15 10) pat = false.
Proof.
  intros Hf Hneq.
  apply eq_vec_false_iff. intro He.
  assert (Hsub : @subrange_vec_dec 16 h 15 10 = bv_extract 10 6 h) by solve_half_slice.
  rewrite Hsub in He.
  assert (Hext : bv_extract 3 3 (bv_extract 10 6 h) = bv_extract 13 3 h).
  { apply bv_eq. apply Z.bits_inj. intro k.
    rewrite !bv_extract_unsigned.
    unfold bv_wrap.
    change (bv_modulus 3) with (2 ^ 3).
    change (bv_modulus 6) with (2 ^ 6).
    destruct (Z_lt_ge_dec k 0).
    - rewrite !Z.testbit_neg_r by lia. reflexivity.
    - destruct (Z_lt_ge_dec k 3).
      + rewrite !Z.mod_pow2_bits_low by lia.
        rewrite !Z.shiftr_spec by lia.
        rewrite Z.mod_pow2_bits_low by lia.
        rewrite Z.shiftr_spec by lia.
        f_equal. lia.
      + rewrite !Z.mod_pow2_bits_high by lia. reflexivity. }
  assert (He' : bv_extract 3 3 (bv_extract 10 6 h) = bv_extract 3 3 pat)
    by (rewrite He; reflexivity).
  rewrite Hext, Hf in He'.
  apply eq_vec_false_iff in Hneq.
  exact (Hneq He').
Qed.

Local Lemma c_j_imm11_slice (h : word16) :
  @concat_vec 8 3
    (@concat_vec 7 1
      (@concat_vec 6 1
        (@concat_vec 5 1
          (@concat_vec 4 1
            (@concat_vec 2 2
              (@concat_vec 1 1 (@subrange_vec_dec 16 h 12 12) (@subrange_vec_dec 16 h 8 8))
              (@subrange_vec_dec 16 h 10 9))
            (@subrange_vec_dec 16 h 6 6))
          (@subrange_vec_dec 16 h 7 7))
        (@subrange_vec_dec 16 h 2 2))
      (@subrange_vec_dec 16 h 11 11))
    (@subrange_vec_dec 16 h 5 3) = rvc_jump_imm11 h.
Proof.
  assert (Hs12 : @subrange_vec_dec 16 h 12 12 = bv_extract 12 1 h) by solve_half_slice.
  assert (Hs8 : @subrange_vec_dec 16 h 8 8 = bv_extract 8 1 h) by solve_half_slice.
  assert (Hs9 : @subrange_vec_dec 16 h 10 9 = bv_extract 9 2 h) by solve_half_slice.
  assert (Hs6 : @subrange_vec_dec 16 h 6 6 = bv_extract 6 1 h) by solve_half_slice.
  assert (Hs7 : @subrange_vec_dec 16 h 7 7 = bv_extract 7 1 h) by solve_half_slice.
  assert (Hs2 : @subrange_vec_dec 16 h 2 2 = bv_extract 2 1 h) by solve_half_slice.
  assert (Hs11 : @subrange_vec_dec 16 h 11 11 = bv_extract 11 1 h) by solve_half_slice.
  assert (Hs3 : @subrange_vec_dec 16 h 5 3 = bv_extract 3 3 h) by solve_half_slice.
  rewrite Hs12, Hs8, Hs9, Hs6, Hs7, Hs2, Hs11, Hs3.
  unfold rvc_jump_imm11, concat_vec.
  apply bv_eq.
  change (bv_unsigned (bv_concat (8 + 3) (bv_concat (7 + 1) (bv_concat (6 + 1)
    (bv_concat (5 + 1) (bv_concat (4 + 1) (bv_concat (2 + 2)
      (bv_concat (1 + 1) (bv_extract 12 1 h) (bv_extract 8 1 h))
      (bv_extract 9 2 h)) (bv_extract 6 1 h)) (bv_extract 7 1 h)) (bv_extract 2 1 h))
    (bv_extract 11 1 h)) (bv_extract 3 3 h)) =
  bv_unsigned (bv_concat (1 + 10) (bv_extract 12 1 h)
    (bv_concat (1 + 9) (bv_extract 8 1 h)
      (bv_concat (2 + 7) (bv_extract 9 2 h)
        (bv_concat (1 + 6) (bv_extract 6 1 h)
          (bv_concat (1 + 5) (bv_extract 7 1 h)
            (bv_concat (1 + 4) (bv_extract 2 1 h)
              (bv_concat (1 + 3) (bv_extract 11 1 h) (bv_extract 3 3 h))))))))).
  rewrite !concat_unsigned_add. cbn; lia.
Qed.

Local Lemma c_branch_imm8_slice (h : word16) :
  @concat_vec 6 2
    (@concat_vec 4 2
      (@concat_vec 3 1
        (@concat_vec 1 2 (@subrange_vec_dec 16 h 12 12) (@subrange_vec_dec 16 h 6 5))
        (@subrange_vec_dec 16 h 2 2))
      (@subrange_vec_dec 16 h 11 10))
    (@subrange_vec_dec 16 h 4 3) = rvc_branch_imm8 h.
Proof.
  assert (Hs12 : @subrange_vec_dec 16 h 12 12 = bv_extract 12 1 h) by solve_half_slice.
  assert (Hs5 : @subrange_vec_dec 16 h 6 5 = bv_extract 5 2 h) by solve_half_slice.
  assert (Hs2 : @subrange_vec_dec 16 h 2 2 = bv_extract 2 1 h) by solve_half_slice.
  assert (Hs10 : @subrange_vec_dec 16 h 11 10 = bv_extract 10 2 h) by solve_half_slice.
  assert (Hs3 : @subrange_vec_dec 16 h 4 3 = bv_extract 3 2 h) by solve_half_slice.
  rewrite Hs12, Hs5, Hs2, Hs10, Hs3.
  unfold rvc_branch_imm8, concat_vec.
  apply bv_eq.
  change (bv_unsigned (bv_concat (6 + 2) (bv_concat (4 + 2) (bv_concat (3 + 1)
    (bv_concat (1 + 2) (bv_extract 12 1 h) (bv_extract 5 2 h))
    (bv_extract 2 1 h)) (bv_extract 10 2 h)) (bv_extract 3 2 h)) =
  bv_unsigned (bv_concat (1 + 7) (bv_extract 12 1 h)
    (bv_concat (2 + 5) (bv_extract 5 2 h)
      (bv_concat (1 + 4) (bv_extract 2 1 h)
        (bv_concat (2 + 2) (bv_extract 10 2 h) (bv_extract 3 2 h)))))).
  rewrite !concat_unsigned_add. cbn; lia.
Qed.

Theorem sail_decode_c_j_runs fallback s h :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 5 ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (ST.C_J (rvc_jump_imm11 h)) s tr.
Proof.
  intros Hc Hq Hf.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hn].
  destruct (sail_run_and_boolM_zca_left fallback s true Hc) as [tzt Hzt].
  destruct (sail_zca_check_runs fallback s Hc) as [tz Hz].
  assert (Hsp : exists tsp, sail_run (with_registers fallback)
    (ST.Defs.and_boolM
      (ST.Defs.and_boolM
        (ST.returnM (@neq_vec 6
          (@concat_vec 5 1
            (@concat_vec 4 1
              (@concat_vec 3 1
                (@concat_vec 1 2 (@subrange_vec_dec 16 h 12 12) (@subrange_vec_dec 16 h 4 3))
                (@subrange_vec_dec 16 h 5 5))
              (@subrange_vec_dec 16 h 2 2))
            (@subrange_vec_dec 16 h 6 6))
          (('b"000000") : mword 6)))
        (Sail.currentlyEnabled ST.Ext_Zca))
      (ST.returnM (false && @eq_vec 5 (@subrange_vec_dec 16 h 11 7) (('b"00010") : mword 5))))
    s false s tsp).
  { destruct (@neq_vec 6
      (@concat_vec 5 1
        (@concat_vec 4 1
          (@concat_vec 3 1
            (@concat_vec 1 2 (@subrange_vec_dec 16 h 12 12) (@subrange_vec_dec 16 h 4 3))
            (@subrange_vec_dec 16 h 5 5))
          (@subrange_vec_dec 16 h 2 2))
        (@subrange_vec_dec 16 h 6 6))
      (('b"000000") : mword 6)).
    - eexists. unfold ST.Defs.and_boolM.
      eapply sail_run_bind.
      + eapply sail_run_bind; [apply SailRunRet | cbn beta iota zeta; exact Hz].
      + cbn beta iota zeta. apply SailRunRet.
    - eexists. unfold ST.Defs.and_boolM.
      eapply sail_run_bind.
      + eapply sail_run_bind; [apply SailRunRet | cbn beta iota zeta; apply SailRunRet].
      + cbn beta iota zeta. apply SailRunRet. }
  destruct Hsp as [tsp Hsp].
  unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  cbn beta zeta. eexists.
  assert (Hs_q : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 1) by now rewrite sail_half_low2.
  assert (Hs_f : @subrange_vec_dec 16 h 15 13 = Z_to_bv 3 5) by now rewrite sail_half_funct3.
  rewrite Hs_q, Hs_f.
  repeat match goal with
  | |- context [@eq_vec _ (@subrange_vec_dec _ h 15 10) ?pat] =>
    rewrite (subrange_15_10_funct3_neq h 5 pat Hf ltac:(reflexivity))
  end.
  repeat reduce_word_test.
  rewrite !Bool.andb_false_r, !Bool.andb_true_r.
  cbn beta iota zeta.
  run_return.
  eapply sail_run_bind; [exact Hn | cbn beta iota zeta].
  repeat run_return.
  eapply sail_run_bind; [exact Hsp | cbn beta iota zeta].
  repeat run_return;
  repeat match goal with
  | |- context [@eq_vec _ (@subrange_vec_dec _ h 15 10) ?pat] =>
    rewrite (subrange_15_10_funct3_neq h 5 pat Hf ltac:(reflexivity))
  end;
  rewrite ?Bool.andb_false_r; cbn beta iota zeta;
  repeat run_return;
  eapply sail_run_bind; [exact Hzt | cbn beta iota zeta];
  repeat run_return;
  rewrite c_j_imm11_slice;
  apply SailRunRet.
Qed.

Theorem sail_decode_c_zero_branch_runs fallback s h (neq : bool) :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 (if neq then 7 else 6) ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (if neq then ST.C_BNEZ (rvc_branch_imm8 h, ST.Cregidx (bv_extract 7 3 h))
              else ST.C_BEQZ (rvc_branch_imm8 h, ST.Cregidx (bv_extract 7 3 h))) s tr.
Proof.
  intros Hc Hq Hf.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hn].
  destruct (sail_zca_check_runs fallback s Hc) as [tz Hz].
  assert (Hsp : exists tsp, sail_run (with_registers fallback)
    (ST.Defs.and_boolM
      (ST.Defs.and_boolM
        (ST.returnM (@neq_vec 6
          (@concat_vec 5 1
            (@concat_vec 4 1
              (@concat_vec 3 1
                (@concat_vec 1 2 (@subrange_vec_dec 16 h 12 12) (@subrange_vec_dec 16 h 4 3))
                (@subrange_vec_dec 16 h 5 5))
              (@subrange_vec_dec 16 h 2 2))
            (@subrange_vec_dec 16 h 6 6))
          (('b"000000") : mword 6)))
        (Sail.currentlyEnabled ST.Ext_Zca))
      (ST.returnM (false && @eq_vec 5 (@subrange_vec_dec 16 h 11 7) (('b"00010") : mword 5))))
    s false s tsp).
  { destruct (@neq_vec 6
      (@concat_vec 5 1
        (@concat_vec 4 1
          (@concat_vec 3 1
            (@concat_vec 1 2 (@subrange_vec_dec 16 h 12 12) (@subrange_vec_dec 16 h 4 3))
            (@subrange_vec_dec 16 h 5 5))
          (@subrange_vec_dec 16 h 2 2))
        (@subrange_vec_dec 16 h 6 6))
      (('b"000000") : mword 6)).
    - eexists. unfold ST.Defs.and_boolM.
      eapply sail_run_bind.
      + eapply sail_run_bind; [apply SailRunRet | cbn beta iota zeta; exact Hz].
      + cbn beta iota zeta. apply SailRunRet.
    - eexists. unfold ST.Defs.and_boolM.
      eapply sail_run_bind.
      + eapply sail_run_bind; [apply SailRunRet | cbn beta iota zeta; apply SailRunRet].
      + cbn beta iota zeta. apply SailRunRet. }
  destruct Hsp as [tsp Hsp].
  destruct neq.
  all: unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  all: cbn beta zeta; eexists.
  all: assert (Hs_q : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 1) by now rewrite sail_half_low2.
  all: assert (Hs_f : @subrange_vec_dec 16 h 15 13 = bv_extract 13 3 h) by apply sail_half_funct3.
  all: rewrite Hs_q, Hs_f, Hf.
  all: repeat match goal with
    | Hf0 : bv_extract 13 3 ?h0 = Z_to_bv 3 _
      |- context [@eq_vec _ (@subrange_vec_dec _ ?h0 15 10) ?pat] =>
      rewrite (subrange_15_10_funct3_neq h0 _ pat Hf0 ltac:(reflexivity))
    end.
  all: repeat reduce_word_test.
  all: rewrite !Bool.andb_false_r, !Bool.andb_true_r.
  all: cbn beta iota zeta.
  all: run_return.
  all: eapply sail_run_bind; [exact Hn | cbn beta iota zeta].
  all: repeat run_return.
  all: eapply sail_run_bind; [exact Hsp | cbn beta iota zeta].
  all: repeat run_return.
  all: repeat match goal with
    | Hf0 : bv_extract 13 3 ?h0 = Z_to_bv 3 _
      |- context [@eq_vec _ (@subrange_vec_dec _ ?h0 15 10) ?pat] =>
      rewrite (subrange_15_10_funct3_neq h0 _ pat Hf0 ltac:(reflexivity))
    end.
  all: rewrite ?Bool.andb_false_r; cbn beta iota zeta.
  all: repeat run_return.
  all: eapply sail_run_bind; [exact Hn | cbn beta iota zeta].
  all: repeat run_return.
  - (* C.BNEZ *)
    assert (Hcreg : Sail.encdec_creg_backwards_matches (@subrange_vec_dec 16 h 9 7) = true)
      by reflexivity;
    rewrite Hcreg; cbn iota;
    (eapply sail_run_bind; [
      assert (Hs_rs : @subrange_vec_dec 16 h 9 7 = bv_extract 7 3 h) by solve_half_slice;
      rewrite Hs_rs, creg_decoding_id;
      eapply sail_run_bind; [exact Hz | cbn beta iota zeta; apply SailRunRet]
    | cbn beta iota zeta; rewrite c_branch_imm8_slice; apply SailRunRet ]).
  - (* C.BEQZ *)
    assert (Hcreg : Sail.encdec_creg_backwards_matches (@subrange_vec_dec 16 h 9 7) = true)
      by reflexivity;
    rewrite Hcreg; cbn iota;
    (eapply sail_run_bind; [
      assert (Hs_rs : @subrange_vec_dec 16 h 9 7 = bv_extract 7 3 h) by solve_half_slice;
      rewrite Hs_rs, creg_decoding_id;
      eapply sail_run_bind; [exact Hz | cbn beta iota zeta; apply SailRunRet]
    | cbn beta iota zeta; rewrite c_branch_imm8_slice; apply SailRunRet ]).
Qed.

Theorem rvc_halfword_jump_runs_any fallback s target :
  (forall T (e : ST.exception) st, fallback T (SI.ExtraOutcome e) st = None) ->
  @access_vec_dec 64 target 0 = Z_to_bv 1 0 ->
  sail_misa_c_enabled s ->
  exists tr, sail_run (with_registers fallback) (Sail.jump_to target)
    s Sail.RETIRE_SUCCESS (put_sail_nextpc s target) tr.
Proof.
  intros Hnoextra H0 Hc.
  destruct (@eq_vec 1 (@access_vec_dec 64 target 1) (Z_to_bv 1 0)) eqn:H1.
  - apply eq_vec_true_iff in H1.
    apply sail_aligned_jump_runs. split; assumption.
  - assert (Hone : @access_vec_dec 64 target 1 = Z_to_bv 1 1).
    { apply eq_vec_false_iff in H1. apply bv_eq.
      pose proof (bv_unsigned_in_range 1 (@access_vec_dec 64 target 1)) as Hr.
      change (0 <= bv_unsigned (@access_vec_dec 64 target 1) < 2) in Hr.
      destruct (Z.eq_dec (bv_unsigned (@access_vec_dec 64 target 1)) 0).
      - exfalso. apply H1. now apply bv_eq.
      - change (bv_unsigned (@access_vec_dec 64 target 1) = 1). lia. }
    destruct (sail_zca_check_runs fallback s Hc) as [tz Hz].
    unfold Sail.jump_to. rewrite H0, Hone.
    unfold Sail.ext_control_check_pc. cbn iota.
    rewrite mr_seq_return.
    lazymatch goal with
    | |- context [ST.Defs.assert_exp ?b ?msg] =>
      let Ha := fresh in
      assert (Ha : ST.Defs.assert_exp b msg = ST.returnM tt) by reflexivity;
      rewrite Ha
    end.
    rewrite mr_lift_return, mr_seq_return.
    replace (Sail.bit_to_bool (Z_to_bv 1 1)) with true by reflexivity.
    unfold ST.Defs.and_boolM.
    rewrite mr_bind_return.
    eexists.
    eapply run_lift_then_catch2; [exact Hnoextra | exact Hz |].
    cbn beta iota zeta. rewrite mr_bind_return.
    econstructor; [reflexivity | constructor].
Qed.

Local Lemma execute_jal_shape_halfword (imm : bv 21) (rd : reg_id) :
  Sail.execute_JAL imm (ST.Regidx rd) =
    ST.Defs.bind (Sail.get_next_pc tt) (fun link =>
      ST.Defs.bind (Sail.get_arch_pc tt) (fun pc =>
        ST.Defs.bind (Sail.jump_to (bv_add pc (sext64 imm))) (fun r =>
          match r with
          | ST.Retire_Success tt =>
              ST.Defs.bind (Sail.wX_bits (ST.Regidx rd) link)
                (fun _ => ST.returnM Sail.RETIRE_SUCCESS)
          | failure => ST.returnM failure
          end))).
Proof. cbn [Sail.execute_JAL]. reflexivity. Qed.

Theorem rvc_execute_jal_halfword_exact fallback h s (imm : bv 21) (rd : reg_id) len :
  (forall T (e : ST.exception) st, fallback T (SI.ExtraOutcome e) st = None) ->
  R_pc h s ->
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  @access_vec_dec 64 (bv_add (hart_pc h) (sext64 imm)) 0 = Z_to_bv 1 0 ->
  sail_misa_c_enabled s ->
  exists tr,
    sail_run (with_registers fallback) (Sail.execute_JAL imm (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (put_sail_nextpc s (bv_add (hart_pc h) (sext64 imm))) rd (sail_nextpc s)) tr.
Proof.
  intros Hnoextra Hpc HR Hnext H0 Hc.
  rewrite execute_jal_shape_halfword.
  destruct (sail_get_next_pc_runs fallback s) as [tlink Hlink].
  destruct (sail_get_arch_pc_runs fallback s) as [tpc Hpc_run].
  destruct (rvc_halfword_jump_runs_any fallback s
    (bv_add (hart_pc h) (sext64 imm)) Hnoextra H0 Hc) as [tj Hjump].
  destruct (sail_wX_bits_runs fallback
    (put_sail_nextpc s (bv_add (hart_pc h) (sext64 imm))) rd
    (sail_nextpc s)) as [tw Hw].
  exists (tlink ++ (tpc ++ (tj ++ (tw ++ []))))%list.
  eapply sail_run_bind; [exact Hlink |].
  eapply sail_run_bind; [exact Hpc_run |].
  eapply sail_run_bind.
  { unfold R_pc in Hpc. rewrite <- Hpc. exact Hjump. }
  eapply sail_run_bind; [exact Hw |].
  constructor.
Qed.

Local Lemma branch_shape_halfword imm (rs1 rs2 : reg_id) op :
  Sail.execute_BTYPE imm (ST.Regidx rs2) (ST.Regidx rs1) op =
    ST.Defs.bind
      (ST.Defs.bind (Sail.rX_bits (ST.Regidx rs1)) (fun x =>
        ST.Defs.bind (Sail.rX_bits (ST.Regidx rs2)) (fun y =>
          ST.returnM (sail_branch_test op x y))))
      (fun taken =>
        if taken then
          ST.Defs.bind (Sail.get_arch_pc tt) (fun pc =>
            Sail.jump_to (bv_add pc (sext64 imm)))
        else ST.returnM Sail.RETIRE_SUCCESS).
Proof. destruct op; reflexivity. Qed.

Theorem rvc_execute_branch_halfword_exact fallback h s (imm : bv 13)
    (rs1 rs2 : reg_id) op len :
  (forall T (e : ST.exception) st, fallback T (SI.ExtraOutcome e) st = None) ->
  R_pc h s ->
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  let taken := eval_branch (vm_bop op) (read_xreg h rs1) (read_xreg h rs2) in
  let target := bv_add (hart_pc h) (sext64 imm) in
  (taken = true -> @access_vec_dec 64 target 0 = Z_to_bv 1 0) ->
  (taken = true -> sail_misa_c_enabled s) ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_BTYPE imm (ST.Regidx rs2) (ST.Regidx rs1) op)
      s Sail.RETIRE_SUCCESS
      (if taken then put_sail_nextpc s target else s) tr.
Proof.
  intros Hnoextra Hpc HR Hfall taken target Htarget Hcm.
  rewrite branch_shape_halfword.
  destruct (sail_rX_bits_runs fallback s rs1) as [tr1 Hr1].
  destruct (sail_rX_bits_runs fallback s rs2) as [tr2 Hr2].
  assert (Hv : sail_branch_test op (sail_xread s rs1) (sail_xread s rs2) = taken).
  { unfold taken. rewrite branch_test_agrees, <- !HR. reflexivity. }
  assert (Htest : sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.rX_bits (ST.Regidx rs1)) (fun x =>
      ST.Defs.bind (Sail.rX_bits (ST.Regidx rs2)) (fun y =>
        ST.returnM (sail_branch_test op x y))))
    s taken s (tr1 ++ (tr2 ++ []))).
  { eapply sail_run_bind; [exact Hr1 |].
    eapply sail_run_bind; [exact Hr2 |].
    rewrite <- Hv. constructor. }
  destruct taken eqn:Ht.
  - destruct (sail_get_arch_pc_runs fallback s) as [tpc Hread].
    destruct (rvc_halfword_jump_runs_any fallback s target Hnoextra
      (Htarget eq_refl) (Hcm eq_refl)) as [tj Hjump].
    exists ((tr1 ++ (tr2 ++ [])) ++ (tpc ++ tj)).
    eapply sail_run_bind; [exact Htest |].
    eapply sail_run_bind; [exact Hread |].
    unfold R_pc in Hpc. rewrite <- Hpc. exact Hjump.
  - exists ((tr1 ++ (tr2 ++ [])) ++ []).
    eapply sail_run_bind; [exact Htest | constructor].
Qed.

Lemma sext64_sign_extend_21 (x : bv 12) :
  sext64 (@Sail.sign_extend' 12 21 x) = sext64 x.
Proof.
  change (sext64 (bv_sign_extend 21 x) = sext64 x).
  unfold sext64. apply bv_eq.
  rewrite !bv_sign_extend_unsigned.
  rewrite (bv_sign_extend_signed 21 x); [reflexivity | lia].
Qed.

Lemma sext64_sign_extend_13 (x : bv 9) :
  sext64 (@Sail.sign_extend' 9 13 x) = sext64 x.
Proof.
  change (sext64 (bv_sign_extend 13 x) = sext64 x).
  unfold sext64. apply bv_eq.
  rewrite !bv_sign_extend_unsigned.
  rewrite (bv_sign_extend_signed 13 x); [reflexivity | lia].
Qed.

Local Lemma hart_pc_even_wrap (pc : word64) :
  bv_bit pc 0 = false ->
  bv_wrap 1 (bv_unsigned pc) = 0.
Proof.
  intro Hpc.
  change (bv_unsigned pc mod 2 = 0).
  change (Z.testbit (bv_unsigned pc) 0 = false) in Hpc.
  rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 1 0) in Hpc by lia.
  change (Z.testbit (bv_unsigned pc mod 2) 0 = false) in Hpc.
  pose proof (Z.mod_pos_bound (bv_unsigned pc) 2 ltac:(lia)) as Hbound.
  destruct (Z.eq_dec (bv_unsigned pc mod 2) 0) as [Hzero|Hnonzero]; [exact Hzero|].
  assert (Hone : bv_unsigned pc mod 2 = 1) by lia.
  rewrite Hone in Hpc. discriminate.
Qed.

Lemma rvc_jump_target_even h half :
  bv_bit (hart_pc h) 0 = false ->
  @access_vec_dec 64
    (bv_add (hart_pc h) (sext64 (@Sail.sign_extend' 12 21 (rvc_jump_delta half)))) 0 = Z_to_bv 1 0.
Proof.
  intro Hpc.
  pose proof (hart_pc_even_wrap (hart_pc h) Hpc) as Hpc'.
  set (delta := rvc_jump_delta half).
  assert (Hdelta : bv_wrap 1 (bv_unsigned delta) = 0).
  { unfold delta. rewrite <- rvc_jump_delta_concat.
    change (bv_unsigned (@concat_vec 11 1 (rvc_jump_imm11 half) ('b"0")))
      with (bv_unsigned (bv_concat (11 + 1) (rvc_jump_imm11 half) ('b"0"))).
    rewrite (concat_unsigned_add 11 1).
    change (bv_unsigned ('b"0" : mword 1)) with 0.
    change ((bv_unsigned (rvc_jump_imm11 half) * 2 + 0) mod 2 = 0).
    rewrite Z.add_0_r. apply Z.mod_mul. lia. }
  assert (Hsigned : bv_wrap 1 (bv_signed (@Sail.sign_extend' 12 21 delta)) = 0).
  { change (bv_wrap 1 (bv_signed (bv_sign_extend 21 delta)) = 0).
    rewrite bv_sign_extend_signed by lia.
    unfold bv_signed, bv_swrap.
    rewrite <- (bv_wrap_sub_idemp_l 1).
    rewrite (bv_wrap_bv_wrap 1 12) by lia.
    rewrite bv_wrap_sub_idemp_l, Z.add_simpl_r. exact Hdelta. }
  change (bv_extract 0 1 (bv_add (hart_pc h) (sext64 (@Sail.sign_extend' 12 21 delta))) = Z_to_bv 1 0).
  unfold sext64.
  apply bv_eq. rewrite bv_extract_0_unsigned, bv_add_unsigned.
  rewrite (bv_wrap_bv_wrap 1 64) by lia.
  rewrite bv_sign_extend_unsigned.
  rewrite <- (bv_wrap_add_idemp 1).
  rewrite (bv_wrap_bv_wrap 1 64) by lia.
  now rewrite Hpc', Hsigned.
Qed.

Lemma rvc_branch_target_even h half :
  bv_bit (hart_pc h) 0 = false ->
  @access_vec_dec 64
    (bv_add (hart_pc h) (sext64 (@Sail.sign_extend' 9 13 (rvc_branch_delta half)))) 0 = Z_to_bv 1 0.
Proof.
  intro Hpc.
  pose proof (hart_pc_even_wrap (hart_pc h) Hpc) as Hpc'.
  set (delta := rvc_branch_delta half).
  assert (Hdelta : bv_wrap 1 (bv_unsigned delta) = 0).
  { unfold delta. rewrite <- rvc_branch_delta_concat.
    change (bv_unsigned (@concat_vec 8 1 (rvc_branch_imm8 half) ('b"0")))
      with (bv_unsigned (bv_concat (8 + 1) (rvc_branch_imm8 half) ('b"0"))).
    rewrite (concat_unsigned_add 8 1).
    change (bv_unsigned ('b"0" : mword 1)) with 0.
    change ((bv_unsigned (rvc_branch_imm8 half) * 2 + 0) mod 2 = 0).
    rewrite Z.add_0_r. apply Z.mod_mul. lia. }
  assert (Hsigned : bv_wrap 1 (bv_signed (@Sail.sign_extend' 9 13 delta)) = 0).
  { change (bv_wrap 1 (bv_signed (bv_sign_extend 13 delta)) = 0).
    rewrite bv_sign_extend_signed by lia.
    unfold bv_signed, bv_swrap.
    rewrite <- (bv_wrap_sub_idemp_l 1).
    rewrite (bv_wrap_bv_wrap 1 9) by lia.
    rewrite bv_wrap_sub_idemp_l, Z.add_simpl_r. exact Hdelta. }
  change (bv_extract 0 1 (bv_add (hart_pc h) (sext64 (@Sail.sign_extend' 9 13 delta))) = Z_to_bv 1 0).
  unfold sext64.
  apply bv_eq. rewrite bv_extract_0_unsigned, bv_add_unsigned.
  rewrite (bv_wrap_bv_wrap 1 64) by lia.
  rewrite bv_sign_extend_unsigned.
  rewrite <- (bv_wrap_add_idemp 1).
  rewrite (bv_wrap_bv_wrap 1 64) by lia.
  now rewrite Hpc', Hsigned.
Qed.

Local Lemma rvc_ctrl_memory_trigger_before_disabled p payload gva :
  Sail.match_memory_trigger_before p payload gva = ST.returnM None.
Proof.
  unfold Sail.match_memory_trigger_before.
  rewrite SailPostlude.sail_sdtrig_disabled. reflexivity.
Qed.

Local Lemma rvc_ctrl_pending_trigger_disabled p :
  Sail.find_highest_priority_pending_trigger p = ST.returnM None.
Proof.
  unfold Sail.find_highest_priority_pending_trigger.
  rewrite SailPostlude.sail_sdtrig_disabled. reflexivity.
Qed.

Local Ltac rvc_ctrl_no_extra :=
  intros T e st; destruct st as [registers memory]; reflexivity.

Local Ltac rvc_ctrl_active_step H :=
  eapply run_lift_then_catch; [rvc_ctrl_no_extra | exact H | cbn beta iota zeta].

Local Ltac rvc_ctrl_active_reg :=
  eapply run_lift_then_catch; [rvc_ctrl_no_extra |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Theorem rvc_control_run_hart_active board mem sampled fetched step_no half ins
    redirected result s_final reentrant t_irq t_reenter t_fetch t_redirect :
  let handle := sail_scalar_physical_effects board in
  sail_misa_c_enabled fetched ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed half) fetched ins fetched tr) ->
  Sail.execute ins = ST.returnM (ST.ExecuteAs redirected) ->
  sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_irq ->
  sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run handle (Sail.fetch tt)
    (sampled, mem) (ST.F_RVC half) (fetched, mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  sail_run handle
    (Sail.execute redirected)
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2), mem)
    result (s_final, mem) t_redirect ->
  exists info tr, sail_run handle (Sail.run_hart_active step_no)
    (sampled, mem) (ST.Step_Execute (result, info)) (s_final, mem) tr.
Proof.
  intros handle Hc [td Hd] Hlower Hirq Hreenter Hfetch Help Hredirect.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hd)
    as Hdec.
  destruct (sail_zca_check_runs reject_effects fetched Hc) as [tz Hz].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hz)
    as Hzca.
  set (s_pc := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2)).
  assert (Hlanding : exists tr, sail_run handle
    (Sail.is_landing_pad_expected tt) (fetched, mem) false (fetched, mem) tr).
  { eexists. unfold Sail.is_landing_pad_expected.
    econstructor; [reflexivity |]. cbn beta. rewrite Help. constructor. }
  destruct Hlanding as [tlp Hlp].
  assert (Hfirst : exists tp, sail_run handle
    (Sail.execute ins) (s_pc, mem) (ST.ExecuteAs redirected) (s_pc, mem) tp).
  { eexists. rewrite Hlower. apply SailRunRet. }
  destruct Hfirst as [tp Htp].
  unfold Sail.run_hart_active. do 2 eexists.
  rvc_ctrl_active_reg.
  rewrite rvc_ctrl_pending_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  rvc_ctrl_active_reg. rvc_ctrl_active_step Hirq.
  try rewrite mr_seq_return.
  rvc_ctrl_active_reg. rvc_ctrl_active_reg. unfold Sail.inVirtualPrivilege.
  rvc_ctrl_active_reg.
  rewrite rvc_ctrl_memory_trigger_before_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  rvc_ctrl_active_reg. rvc_ctrl_active_step Hreenter. rvc_ctrl_active_step Hfetch.
  cbn [Sail.ext_fetch_hook Sail.sail_instr_announce Sail.fetch_callback].
  rvc_ctrl_active_reg. rvc_ctrl_active_reg. rvc_ctrl_active_reg.
  unfold Sail.inVirtualPrivilege. rvc_ctrl_active_reg.
  rewrite rvc_ctrl_memory_trigger_before_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  rvc_ctrl_active_step Hdec.
  cbn [Sail.get_config_print_instr]. repeat rewrite mr_seq_return.
  rvc_ctrl_active_step Hlp.
  cbn beta iota zeta.
  rvc_ctrl_active_step Hzca.
  cbn beta iota zeta.
  rvc_ctrl_active_reg.
  eapply run_lift_then_catch2; [rvc_ctrl_no_extra | |].
  { econstructor; [reflexivity | constructor]. }
  cbn beta iota zeta.
  rvc_ctrl_active_step Htp.
  cbn beta iota zeta.
  eapply run_lift_then_catch2; [rvc_ctrl_no_extra | exact Hredirect |].
  cbn beta iota zeta. constructor.
Qed.

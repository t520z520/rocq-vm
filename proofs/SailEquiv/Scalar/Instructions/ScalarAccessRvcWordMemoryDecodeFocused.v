(** * RV64 C.LW and C.SW source decode and Sail redirection *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun Bitfield
  JumpAlignment RvcDecode ScalarAccessRvcControlDecode MemComposition.

Open Scope Z_scope.

Local Lemma split_word_at_focused n m (w : bv (n + m)) :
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

Local Lemma split_word_prefix_focused n m k (w : bv k) :
  bv_concat (n + m) (bv_extract m n w) (bv_extract 0 m w) = bv_extract 0 (n + m) w.
Proof.
  pose proof (split_word_at_focused n m (bv_extract 0 (n + m) w)) as H.
  rewrite !MemComposition.bv_extract_extract in H by lia.
  exact H.
Qed.

Definition rvc_word_memory_uimm (h : word16) : bv 5 :=
  bv_concat 5 (bv_concat 4 (bv_extract 5 1 h) (bv_extract 10 3 h))
    (bv_extract 6 1 h).

Definition rvc_word_memory_offset (h : word16) : bv 7 :=
  bv_concat 7 (bv_extract 5 1 h)
    (bv_concat 6 (bv_extract 10 3 h)
      (bv_concat 3 (bv_extract 6 1 h) (Z_to_bv 2 0))).

Definition rvc_word_memory_encoding (store : bool)
    (middle base : bv 3) (bit6 bit5 : bv 1) (operand : bv 3) : word16 :=
  bv_concat 16 (Z_to_bv 3 (if store then 6 else 2))
    (bv_concat 13 middle (bv_concat 10 base
      (bv_concat 7 bit6 (bv_concat 6 bit5 (bv_concat 5 operand (Z_to_bv 2 0)))))).

Local Ltac join_word_prefix upper lower raw :=
  let Hjoin := fresh "Hjoin" in
  let width := eval compute in (upper + lower)%N in
  pose proof (split_word_prefix_focused upper lower 16%N raw) as Hjoin;
  change (bv_concat width (bv_extract lower upper raw) (bv_extract 0 lower raw) =
    bv_extract 0 width raw) in Hjoin;
  rewrite Hjoin; clear Hjoin.

Lemma rvc_word_memory_encoding_from_fields h (store : bool) :
  bv_extract 0 2 h = Z_to_bv 2 0 ->
  bv_extract 13 3 h = Z_to_bv 3 (if store then 6 else 2) ->
  h = rvc_word_memory_encoding store (bv_extract 10 3 h) (bv_extract 7 3 h)
    (bv_extract 6 1 h) (bv_extract 5 1 h) (bv_extract 2 3 h).
Proof.
  intros Hq Hf. symmetry. unfold rvc_word_memory_encoding.
  rewrite <- Hq, <- Hf.
  join_word_prefix 3%N 2%N h.
  join_word_prefix 1%N 5%N h.
  join_word_prefix 1%N 6%N h.
  join_word_prefix 3%N 7%N h.
  join_word_prefix 3%N 10%N h.
  join_word_prefix 3%N 13%N h.
  apply extract_all.
Qed.

Definition sail_rvc_word_memory_instruction (store : bool) (h : word16) :
    ST.instruction :=
  let fields := (rvc_word_memory_uimm h, ST.Cregidx (bv_extract 7 3 h),
    ST.Cregidx (bv_extract 2 3 h)) in
  if store then ST.C_SW fields else ST.C_LW fields.

Definition sail_rvc_word_memory_redirect (store : bool) (h : word16) :
    ST.instruction :=
  let imm := bv_zero_extend 12 (rvc_word_memory_offset h) in
  let base := ST.Regidx (rvc_reg (bv_extract 7 3 h)) in
  let operand := ST.Regidx (rvc_reg (bv_extract 2 3 h)) in
  if store then ST.STORE (imm, operand, base, 4)
  else ST.LOAD (imm, base, operand, false, 4).

Lemma rvc_word_memory_offset_concat h :
  @concat_vec 5 2 (rvc_word_memory_uimm h) ('b"00") =
  rvc_word_memory_offset h.
Proof.
  unfold rvc_word_memory_uimm, rvc_word_memory_offset, concat_vec.
  apply bv_eq.
  change (bv_unsigned (bv_concat (5 + 2)
    (bv_concat (4 + 1) (bv_concat (1 + 3) (bv_extract 5 1 h) (bv_extract 10 3 h))
      (bv_extract 6 1 h)) (Z_to_bv 2 0)) =
    bv_unsigned (bv_concat (1 + 6) (bv_extract 5 1 h)
      (bv_concat (3 + 3) (bv_extract 10 3 h)
        (bv_concat (1 + 2) (bv_extract 6 1 h) (Z_to_bv 2 0))))).
  rewrite !concat_unsigned_add. cbn. lia.
Qed.

Lemma rvc_word_memory_sign_extended_offset h :
  sext64 (bv_zero_extend 12 (rvc_word_memory_offset h)) =
  zext64 (rvc_word_memory_offset h).
Proof.
  pose proof (bv_unsigned_in_range 7 (rvc_word_memory_offset h)) as Hoff.
  change (0 <= bv_unsigned (rvc_word_memory_offset h) < 128) in Hoff.
  apply bv_eq. unfold sext64, zext64.
  rewrite bv_sign_extend_unsigned, bv_zero_extend_signed.
  rewrite bv_zero_extend_unsigned by lia.
  rewrite bv_swrap_small by (change
    (-2048 <= bv_unsigned (rvc_word_memory_offset h) < 2048); lia).
  apply bv_wrap_small.
  change (0 <= bv_unsigned (rvc_word_memory_offset h) < 18446744073709551616).
  lia.
Qed.

Lemma source_rvc_word_memory_decode h (store : bool) :
  bv_extract 0 2 h = Z_to_bv 2 0 ->
  bv_extract 13 3 h = Z_to_bv 3 (if store then 6 else 2) ->
  decode16 h =
    Some (if store then
      I_Store W4 (rvc_reg (bv_extract 7 3 h)) (rvc_reg (bv_extract 2 3 h))
        (zext64 (rvc_word_memory_offset h))
    else I_Load W4 true (rvc_reg (bv_extract 2 3 h)) (rvc_reg (bv_extract 7 3 h))
      (zext64 (rvc_word_memory_offset h))).
Proof.
  intros Hq Hf.
  unfold decode16. cbn beta zeta. destruct store;
    rewrite Hq, Hf; reflexivity.
Qed.

Lemma sail_rvc_word_memory_execute_redirect store h :
  Sail.execute (sail_rvc_word_memory_instruction store h) =
  ST.returnM (ST.ExecuteAs (sail_rvc_word_memory_redirect store h)).
Proof.
  destruct store;
  [ change (ST.returnM (Sail.execute_C_SW (rvc_word_memory_uimm h)
      (ST.Cregidx (bv_extract 7 3 h)) (ST.Cregidx (bv_extract 2 3 h))) =
      ST.returnM (ST.ExecuteAs (sail_rvc_word_memory_redirect true h)))
  | change (ST.returnM (Sail.execute_C_LW (rvc_word_memory_uimm h)
      (ST.Cregidx (bv_extract 7 3 h)) (ST.Cregidx (bv_extract 2 3 h))) =
      ST.returnM (ST.ExecuteAs (sail_rvc_word_memory_redirect false h))) ].
  all: cbv beta iota zeta delta [Sail.execute_C_SW Sail.execute_C_LW sail_rvc_word_memory_redirect].
  all: rewrite !sail_creg2reg_idx_eq, rvc_word_memory_offset_concat; reflexivity.
Qed.

Local Ltac solve_half_slice :=
  unfold subrange_vec_dec;
  rewrite autocast_refl;
  unfold to_word_idx;
  rewrite MachineWord.cast_idx_refl;
  reflexivity.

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

Local Ltac run_return :=
  eapply sail_run_bind; [apply SailRunRet | cbn beta iota zeta].

Theorem sail_decode_rvc_word_memory_runs fallback s h (store : bool) :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 0 ->
  bv_extract 13 3 h = Z_to_bv 3 (if store then 6 else 2) ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (sail_rvc_word_memory_instruction store h) s tr.
Proof.
  intros Hc Hq Hf.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hnop].
  destruct (sail_zca_check_runs fallback s Hc) as [tz Hzca].
  assert (Hs_q : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 0)
    by now rewrite sail_half_low2.
  assert (Hs_f : @subrange_vec_dec 16 h 15 13 = bv_extract 13 3 h)
    by apply sail_half_funct3.
  assert (Hs5 : @subrange_vec_dec 16 h 5 5 = bv_extract 5 1 h) by solve_half_slice.
  assert (Hs6 : @subrange_vec_dec 16 h 6 6 = bv_extract 6 1 h) by solve_half_slice.
  assert (Hs12 : @subrange_vec_dec 16 h 12 10 = bv_extract 10 3 h) by solve_half_slice.
  assert (Hs9 : @subrange_vec_dec 16 h 9 7 = bv_extract 7 3 h) by solve_half_slice.
  assert (Hs4 : @subrange_vec_dec 16 h 4 2 = bv_extract 2 3 h) by solve_half_slice.
  destruct store.
  all: unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  all: cbn beta zeta; eexists.
  all: rewrite Hs_q, Hs_f, Hf.
  all: repeat reduce_word_test.
  all: cbn [Sail.encdec_creg_backwards_matches Sail.xlen].
  all: rewrite ?Bool.andb_false_r, ?Bool.andb_true_r.
  all: cbn beta iota zeta.
  all: run_return.
  all: eapply sail_run_bind; [exact Hnop | cbn beta iota zeta].
  all: repeat run_return.
  all: rewrite !Hs9, !Hs4, !ScalarAccessRvcControlDecode.creg_decoding_id.
  all: cbn beta iota zeta.
  all: rewrite Hs5, Hs6, Hs12.
  all: eapply sail_run_bind;
    [ eapply sail_run_bind; [exact Hzca | cbn beta iota zeta; apply SailRunRet]
    | cbn beta iota zeta; apply SailRunRet ].
Qed.

Theorem rvc_word_memory_decode_execute_agrees fallback s h (store : bool) :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 0 ->
  bv_extract 13 3 h = Z_to_bv 3 (if store then 6 else 2) ->
  let imm := sext64 (bv_zero_extend 12 (rvc_word_memory_offset h)) in
  let base := rvc_reg (bv_extract 7 3 h) in
  let operand := rvc_reg (bv_extract 2 3 h) in
  decode16 h =
    Some (if store then I_Store W4 base operand imm
          else I_Load W4 true operand base imm) /\
  exists tr,
    sail_run (with_registers fallback) (Sail.ext_decode_compressed h) s
      (sail_rvc_word_memory_instruction store h) s tr /\
    Sail.execute (sail_rvc_word_memory_instruction store h) =
      ST.returnM (ST.ExecuteAs (sail_rvc_word_memory_redirect store h)).
Proof.
  intros Hc Hq Hf. cbn beta zeta.
  split.
  - rewrite rvc_word_memory_sign_extended_offset.
    now apply source_rvc_word_memory_decode.
  - destruct (sail_decode_rvc_word_memory_runs fallback s h store Hc Hq Hf)
      as [tr Hdecode].
    exists tr. split; [exact Hdecode | apply sail_rvc_word_memory_execute_redirect].
Qed.

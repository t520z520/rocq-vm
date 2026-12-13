(** * RV64 C.LDSP and C.SDSP source decode and Sail redirection *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun Bitfield
  JumpAlignment RvcDecode RvcEquiv_MoreOps.

Open Scope Z_scope.

Definition rvc_stack_doubleword_memory_operand (store : bool) (h : word16) : reg_id :=
  if store then bv_extract 2 5 h else bv_extract 7 5 h.

Definition rvc_stack_doubleword_memory_uimm (store : bool) (h : word16) : bv 6 :=
  if store then bv_concat 6 (bv_extract 7 3 h) (bv_extract 10 3 h)
  else bv_concat 6 (bv_concat 4 (bv_extract 2 3 h) (bv_extract 12 1 h))
    (bv_extract 5 2 h).

Definition rvc_stack_doubleword_memory_offset (store : bool) (h : word16) : bv 9 :=
  if store then
    bv_concat 9 (bv_extract 7 3 h) (bv_concat 6 (bv_extract 10 3 h) (Z_to_bv 3 0))
  else
    bv_concat 9 (bv_extract 2 3 h)
      (bv_concat 6 (bv_extract 12 1 h) (bv_concat 5 (bv_extract 5 2 h) (Z_to_bv 3 0))).

Definition sail_rvc_stack_doubleword_memory_instruction (store : bool) (h : word16) :
    ST.instruction :=
  let fields := (rvc_stack_doubleword_memory_uimm store h,
    ST.Regidx (rvc_stack_doubleword_memory_operand store h)) in
  if store then ST.C_SDSP fields else ST.C_LDSP fields.

Definition sail_rvc_stack_doubleword_memory_redirect (store : bool) (h : word16) :
    ST.instruction :=
  let imm := bv_zero_extend 12 (rvc_stack_doubleword_memory_offset store h) in
  let operand := ST.Regidx (rvc_stack_doubleword_memory_operand store h) in
  let sp := ST.Regidx rvc_x2 in
  if store then ST.STORE (imm, operand, sp, 8)
  else ST.LOAD (imm, sp, operand, false, 8).

Lemma rvc_stack_doubleword_memory_offset_concat store h :
  @concat_vec 6 3 (rvc_stack_doubleword_memory_uimm store h) ('b"000") =
  rvc_stack_doubleword_memory_offset store h.
Proof.
  destruct store; unfold rvc_stack_doubleword_memory_uimm, rvc_stack_doubleword_memory_offset, concat_vec;
    apply bv_eq.
  - change (bv_unsigned (bv_concat (6 + 3)
      (bv_concat (3 + 3) (bv_extract 7 3 h) (bv_extract 10 3 h)) (Z_to_bv 3 0)) =
      bv_unsigned (bv_concat (3 + 6) (bv_extract 7 3 h)
        (bv_concat (3 + 3) (bv_extract 10 3 h) (Z_to_bv 3 0)))).
    rewrite !concat_unsigned_add. cbn. lia.
  - change (bv_unsigned (bv_concat (6 + 3)
      (bv_concat (4 + 2) (bv_concat (3 + 1) (bv_extract 2 3 h) (bv_extract 12 1 h))
        (bv_extract 5 2 h)) (Z_to_bv 3 0)) =
      bv_unsigned (bv_concat (3 + 6) (bv_extract 2 3 h)
        (bv_concat (1 + 5) (bv_extract 12 1 h)
          (bv_concat (2 + 3) (bv_extract 5 2 h) (Z_to_bv 3 0))))).
    rewrite !concat_unsigned_add. cbn. lia.
Qed.

Lemma rvc_stack_doubleword_memory_sign_extended_offset store h :
  sext64 (bv_zero_extend 12 (rvc_stack_doubleword_memory_offset store h)) =
  zext64 (rvc_stack_doubleword_memory_offset store h).
Proof.
  pose proof (bv_unsigned_in_range 9 (rvc_stack_doubleword_memory_offset store h)) as Hoff.
  change (0 <= bv_unsigned (rvc_stack_doubleword_memory_offset store h) < 512) in Hoff.
  apply bv_eq. unfold sext64, zext64.
  rewrite bv_sign_extend_unsigned, bv_zero_extend_signed.
  rewrite bv_zero_extend_unsigned by lia.
  rewrite bv_swrap_small by (change
    (-2048 <= bv_unsigned (rvc_stack_doubleword_memory_offset store h) < 2048); lia).
  apply bv_wrap_small.
  change (0 <= bv_unsigned (rvc_stack_doubleword_memory_offset store h) < 18446744073709551616).
  lia.
Qed.

Lemma source_rvc_stack_doubleword_memory_decode h (store : bool) :
  bv_extract 0 2 h = Z_to_bv 2 2 ->
  bv_extract 13 3 h = Z_to_bv 3 (if store then 7 else 3) ->
  (store = false -> bv_unsigned (bv_extract 7 5 h) <> 0) ->
  let operand := rvc_stack_doubleword_memory_operand store h in
  let imm := zext64 (rvc_stack_doubleword_memory_offset store h) in
  decode16 h =
    Some (if store then I_Store W8 rvc_x2 operand imm
          else I_Load W8 true operand rvc_x2 imm).
Proof.
  intros Hq Hf Hnz. unfold decode16. cbn beta zeta.
  destruct store; rewrite Hq, Hf; [reflexivity|].
  cbn iota. rewrite (bool_decide_eq_false_2 _ (Hnz eq_refl)). reflexivity.
Qed.

Lemma sail_rvc_stack_doubleword_memory_execute_redirect store h :
  Sail.execute (sail_rvc_stack_doubleword_memory_instruction store h) =
  ST.returnM (ST.ExecuteAs (sail_rvc_stack_doubleword_memory_redirect store h)).
Proof.
  destruct store;
  [ change (ST.returnM (Sail.execute_C_SDSP (rvc_stack_doubleword_memory_uimm true h)
      (ST.Regidx (bv_extract 2 5 h))) =
      ST.returnM (ST.ExecuteAs (sail_rvc_stack_doubleword_memory_redirect true h)))
  | change (ST.returnM (Sail.execute_C_LDSP (rvc_stack_doubleword_memory_uimm false h)
      (ST.Regidx (bv_extract 7 5 h))) =
      ST.returnM (ST.ExecuteAs (sail_rvc_stack_doubleword_memory_redirect false h))) ].
  all: cbv beta iota zeta delta
    [Sail.execute_C_SDSP Sail.execute_C_LDSP sail_rvc_stack_doubleword_memory_redirect].
  all: rewrite rvc_stack_doubleword_memory_offset_concat; reflexivity.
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

Local Ltac run_stack_memory_decode_prefix Hnop Haddi16sp :=
  repeat reduce_word_test;
  rewrite !Bool.andb_false_r, !Bool.andb_true_r;
  cbn beta iota zeta;
  rewrite RvcEquiv_MoreOps.skip_ntl;
  repeat first [run_return | eapply sail_run_bind; [exact Hnop | cbn beta iota zeta]];
  rewrite RvcEquiv_MoreOps.addi16sp_imm6_slice;
  eapply sail_run_bind; [exact Haddi16sp | cbn beta iota zeta];
  repeat first [run_return | eapply sail_run_bind; [exact Hnop | cbn beta iota zeta]].

Lemma sail_decode_rvc_ldsp_runs fallback s h :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 2 ->
  bv_extract 13 3 h = Z_to_bv 3 3 ->
  bv_unsigned (bv_extract 7 5 h) <> 0 ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (sail_rvc_stack_doubleword_memory_instruction false h) s tr.
Proof.
  intros Hc Hq Hf Hrd.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hnop].
  destruct (sail_run_and_boolM_zca_right fallback s Hc) as [tz Hzca].
  destruct (sail_nested_zca_rejects fallback s
    (@neq_vec 6 (rvc_addi16sp_imm6 h) ('b"000000")) Hc) as [tx Haddi16sp].
  assert (Hs_q : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 2) by now rewrite sail_half_low2.
  assert (Hs_f : @subrange_vec_dec 16 h 15 13 = Z_to_bv 3 3) by now rewrite sail_half_funct3.
  assert (Hs4 : @subrange_vec_dec 16 h 4 2 = bv_extract 2 3 h) by solve_half_slice.
  assert (Hs6 : @subrange_vec_dec 16 h 6 5 = bv_extract 5 2 h) by solve_half_slice.
  assert (Hmatch : Sail.encdec_reg_backwards_matches
    (@subrange_vec_dec 16 h 11 7) = true) by reflexivity.
  assert (Hnonzero : ST.Regidx (bv_extract 7 5 h) <> Sail.zreg).
  { intro Heq. inversion Heq as [Hb]. exact (Hrd Hb). }
  assert (Hneq : Instances.generic_neq (ST.Regidx (bv_extract 7 5 h)) Sail.zreg = true).
  { unfold Instances.generic_neq, Instances.generic_eq.
    apply Bool.negb_true_iff, bool_decide_eq_false_2. exact Hnonzero. }
  assert (Hguard : exists tr, sail_run (with_registers fallback)
    (ST.Defs.and_boolM (ST.returnM true)
      (ST.Defs.and_boolM (ST.returnM true) (Sail.currentlyEnabled ST.Ext_Zca)))
    s true s tr).
  { eexists. unfold ST.Defs.and_boolM at 1.
    eapply sail_run_bind; [apply SailRunRet | cbn beta iota zeta; exact Hzca]. }
  destruct Hguard as [tg Hguard].
  unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  cbn beta zeta. eexists. rewrite Hs_q, Hs_f.
  run_stack_memory_decode_prefix Hnop Haddi16sp.
  rewrite Hmatch. cbn iota.
  rewrite sail_half_rd, RvcDecode.reg_decoding_id.
  eapply sail_run_bind.
  - run_return. eapply sail_run_bind.
    + lazymatch goal with
      | |- sail_run _ (ST.Defs.and_boolM (ST.returnM ?test) _) _ _ _ _ =>
        replace test with true by (symmetry; exact Hneq)
      end.
      exact Hguard.
    + cbn beta iota zeta.
      rewrite Hs4, sail_half_imm_bit, Hs6. apply SailRunRet.
  - cbn beta iota zeta. apply SailRunRet.
Qed.

Lemma sail_decode_rvc_sdsp_runs fallback s h :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 2 ->
  bv_extract 13 3 h = Z_to_bv 3 7 ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (sail_rvc_stack_doubleword_memory_instruction true h) s tr.
Proof.
  intros Hc Hq Hf.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hnop].
  destruct (sail_run_and_boolM_zca_right fallback s Hc) as [tz Hzca].
  destruct (sail_nested_zca_rejects fallback s
    (@neq_vec 6 (rvc_addi16sp_imm6 h) ('b"000000")) Hc) as [tx Haddi16sp].
  assert (Hs_q : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 2) by now rewrite sail_half_low2.
  assert (Hs_f : @subrange_vec_dec 16 h 15 13 = Z_to_bv 3 7) by now rewrite sail_half_funct3.
  assert (Hs9 : @subrange_vec_dec 16 h 9 7 = bv_extract 7 3 h) by solve_half_slice.
  assert (Hs12 : @subrange_vec_dec 16 h 12 10 = bv_extract 10 3 h) by solve_half_slice.
  assert (Hmatch : Sail.encdec_reg_backwards_matches
    (@subrange_vec_dec 16 h 6 2) = true) by reflexivity.
  unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  cbn beta zeta. eexists. rewrite Hs_q, Hs_f.
  run_stack_memory_decode_prefix Hnop Haddi16sp.
  rewrite Hmatch. cbn iota.
  rewrite sail_half_imm_low, RvcDecode.reg_decoding_id.
  eapply sail_run_bind.
  - run_return.
    eapply sail_run_bind; [exact Hzca | cbn beta iota zeta].
    rewrite Hs9, Hs12. apply SailRunRet.
  - cbn beta iota zeta. apply SailRunRet.
Qed.

Theorem rvc_stack_doubleword_memory_decode_execute_agrees fallback s h (store : bool) :
  sail_misa_c_enabled s ->
  bv_extract 0 2 h = Z_to_bv 2 2 ->
  bv_extract 13 3 h = Z_to_bv 3 (if store then 7 else 3) ->
  (store = false -> bv_unsigned (bv_extract 7 5 h) <> 0) ->
  let imm := sext64 (bv_zero_extend 12 (rvc_stack_doubleword_memory_offset store h)) in
  let operand := rvc_stack_doubleword_memory_operand store h in
  decode16 h = Some (if store then I_Store W8 rvc_x2 operand imm
                     else I_Load W8 true operand rvc_x2 imm) /\
  exists tr,
    sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
      s (sail_rvc_stack_doubleword_memory_instruction store h) s tr /\
    Sail.execute (sail_rvc_stack_doubleword_memory_instruction store h) =
      ST.returnM (ST.ExecuteAs (sail_rvc_stack_doubleword_memory_redirect store h)).
Proof.
  intros Hc Hq Hf Hnz. cbn beta zeta.
  split.
  - rewrite rvc_stack_doubleword_memory_sign_extended_offset.
    now apply source_rvc_stack_doubleword_memory_decode.
  - destruct store.
    + destruct (sail_decode_rvc_sdsp_runs fallback s h Hc Hq Hf) as [tr Hdecode].
      exists tr. exact (conj Hdecode (sail_rvc_stack_doubleword_memory_execute_redirect true h)).
    + destruct (sail_decode_rvc_ldsp_runs fallback s h Hc Hq Hf (Hnz eq_refl)) as [tr Hdecode].
      exists tr. exact (conj Hdecode (sail_rvc_stack_doubleword_memory_execute_redirect false h)).
Qed.

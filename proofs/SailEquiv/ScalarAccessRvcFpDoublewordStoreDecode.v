(** * Generated C.FSDSP decoder path and source decode *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun Bitfield
  JumpAlignment RvcDecode RvcEquiv_MoreOps MemComposition.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpDoublewordMemoryDecode
  ScalarAccessRvcStackDoublewordMemoryDecode ScalarAccessFpStoreExecution.

Open Scope Z_scope.

Definition rvc_fp_doubleword_stack_store_uimm (h : word16) : bv 6 :=
  bv_concat 6 (bv_extract 7 3 h) (bv_extract 10 3 h).

Definition sail_rvc_fsdsp_instruction (h : word16) : ST.instruction :=
  ST.C_FSDSP (rvc_fp_doubleword_stack_store_uimm h,
    Sail.encdec_freg_backwards (bv_extract 2 5 h)).

Definition sail_rvc_fsdsp_redirect (h : word16) : ST.instruction :=
  let imm := bv_zero_extend 12
    (@concat_vec 6 3 (rvc_fp_doubleword_stack_store_uimm h) ('b"000")) in
  ST.STORE_FP (imm, Sail.encdec_freg_backwards (bv_extract 2 5 h),
    ST.Regidx rvc_x2, 8).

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
    rewrite Htest; clear Htest
  end.

Local Ltac run_return :=
  eapply sail_run_bind; [apply SailRunRet | cbn beta iota zeta].

Local Lemma rvc_funct3_5_rejects_top4 (h : word16) (p : bv 4) :
  bv_extract 13 3 h = Z_to_bv 3 5 ->
  bv_extract 1 3 p <> Z_to_bv 3 5 ->
  eq_vec (@subrange_vec_dec 16 h 15 12) p = false.
Proof.
  intros Hf Hneq.
  assert (Hs : @subrange_vec_dec 16 h 15 12 = bv_extract 12 4 h) by solve_half_slice.
  rewrite Hs. apply eq_vec_false_iff. intro Heq.
  pose proof (f_equal (bv_extract 1 3) Heq) as Htop.
  pose proof (MemComposition.bv_extract_extract 1 3 12 4 16 h ltac:(lia)) as Hextract.
  change (bv_extract 1 3 (bv_extract 12 4 h) = bv_extract 13 3 h) in Hextract.
  rewrite Hf in Hextract. assert (bv_extract 1 3 p = Z_to_bv 3 5) by congruence.
  contradiction.
Qed.

Local Lemma rvc_funct3_5_rejects_top6 (h : word16) (p : bv 6) :
  bv_extract 13 3 h = Z_to_bv 3 5 ->
  bv_extract 3 3 p <> Z_to_bv 3 5 ->
  eq_vec (@subrange_vec_dec 16 h 15 10) p = false.
Proof.
  intros Hf Hneq.
  assert (Hs : @subrange_vec_dec 16 h 15 10 = bv_extract 10 6 h) by solve_half_slice.
  rewrite Hs. apply eq_vec_false_iff. intro Heq.
  pose proof (f_equal (bv_extract 3 3) Heq) as Htop.
  pose proof (MemComposition.bv_extract_extract 3 3 10 6 16 h ltac:(lia)) as Hextract.
  change (bv_extract 3 3 (bv_extract 10 6 h) = bv_extract 13 3 h) in Hextract.
  rewrite Hf in Hextract. assert (bv_extract 3 3 p = Z_to_bv 3 5) by congruence.
  contradiction.
Qed.

Lemma sail_decode_rvc_fsdsp_runs_with_guard fallback s h :
  sail_misa_c_enabled s ->
  (exists tzcd, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_Zcd) s true s tzcd) ->
  bv_extract 0 2 h = Z_to_bv 2 2 ->
  bv_extract 13 3 h = Z_to_bv 3 5 ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (sail_rvc_fsdsp_instruction h) s tr.
Proof.
  intros Hc [tzcd Hzcd] Hq Hf.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hnop].
  destruct (sail_run_and_boolM_zca_right fallback s Hc) as [tz Hzca].
  destruct (sail_nested_zca_rejects fallback s
    (@neq_vec 6 (rvc_addi16sp_imm6 h) ('b"000000")) Hc) as [tx Haddi16sp].
  assert (Hs_q : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 2)
    by now rewrite sail_half_low2.
  assert (Hs_f : @subrange_vec_dec 16 h 15 13 = Z_to_bv 3 5)
    by now rewrite sail_half_funct3.
  assert (Hs_rs2 : @subrange_vec_dec 16 h 6 2 = bv_extract 2 5 h)
    by solve_half_slice.
  assert (Hmatch : Sail.encdec_freg_backwards_matches
    (@subrange_vec_dec 16 h 6 2) = true) by reflexivity.
  unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  cbn beta zeta. eexists. rewrite !Hs_q, !Hs_f, !Hmatch.
  repeat reduce_word_test.
  rewrite !Bool.andb_false_r, !Bool.andb_true_r.
  cbn beta iota zeta.
  rewrite RvcEquiv_MoreOps.skip_ntl.
  repeat first [run_return | eapply sail_run_bind; [exact Hnop | cbn beta iota zeta]].
  rewrite RvcEquiv_MoreOps.addi16sp_imm6_slice.
  eapply sail_run_bind; [exact Haddi16sp | cbn beta iota zeta].
  repeat first [run_return | eapply sail_run_bind; [exact Hnop | cbn beta iota zeta]].
  assert (Hjr : eq_vec (@subrange_vec_dec 16 h 15 12)
    (MachineWord.N_to_word (MachineWord.Z_idx 4) (HexString.Raw.to_N "8" 0)) = false).
  { assert (Hl : MachineWord.N_to_word (MachineWord.Z_idx 4)
      (HexString.Raw.to_N "8" 0) = ('b"1000" : bv 4)) by reflexivity.
    rewrite Hl. apply rvc_funct3_5_rejects_top4; [exact Hf | vm_compute; discriminate]. }
  assert (Hjalr : eq_vec (@subrange_vec_dec 16 h 15 12)
    (MachineWord.N_to_word (MachineWord.Z_idx 4) (HexString.Raw.to_N "9" 0)) = false).
  { assert (Hl : MachineWord.N_to_word (MachineWord.Z_idx 4)
      (HexString.Raw.to_N "9" 0) = ('b"1001" : bv 4)) by reflexivity.
    rewrite Hl. apply rvc_funct3_5_rejects_top4; [exact Hf | vm_compute; discriminate]. }
  assert (Hebreak : eq_vec h
    (MachineWord.N_to_word (MachineWord.Z_idx 16) (HexString.Raw.to_N "9002" 0)) = false).
  { apply eq_vec_false_iff. intro Heq.
    pose proof (f_equal (bv_extract 13 3) Heq) as Hslice.
    assert (Hconstant : bv_extract 13 3
      (MachineWord.N_to_word (MachineWord.Z_idx 16) (HexString.Raw.to_N "9002" 0))
        = Z_to_bv 3 4) by reflexivity.
    rewrite Hconstant, Hf in Hslice. discriminate. }
  assert (Hnot_zcb : eq_vec (@subrange_vec_dec 16 h 15 10) ('b"100111") = false).
  { apply rvc_funct3_5_rejects_top6; [exact Hf | vm_compute; discriminate]. }
  cbn beta iota zeta. rewrite Hjr.
  rewrite Bool.andb_false_l, Bool.andb_false_r. cbn beta iota zeta.
  eapply sail_run_bind.
  - apply SailRunRet.
  - cbn beta iota zeta.
    rewrite Hjalr. rewrite Bool.andb_false_l, Bool.andb_false_r. cbn beta iota zeta.
    eapply sail_run_bind.
    + apply SailRunRet.
    + cbn beta iota zeta.
      eapply sail_run_bind.
      * apply SailRunRet.
      * cbn beta iota zeta.
        rewrite Hebreak, Hnot_zcb. cbn beta iota zeta.
        eapply sail_run_bind; [exact Hnop | cbn beta iota zeta].
        repeat (eapply sail_run_bind; [apply SailRunRet | cbn beta iota zeta]).
        cbn beta iota zeta.
        eapply sail_run_bind.
        -- eapply sail_run_bind; [exact Hzcd | cbn beta iota zeta; apply SailRunRet].
        -- cbn beta iota zeta. rewrite Hs_rs2.
           apply SailRunRet.
Qed.

Lemma sail_rvc_fsdsp_execute_as h :
  Sail.execute (sail_rvc_fsdsp_instruction h) =
    ST.returnM (ST.ExecuteAs (sail_rvc_fsdsp_redirect h)).
Proof.
  unfold sail_rvc_fsdsp_instruction, sail_rvc_fsdsp_redirect.
  cbv beta iota zeta delta [Sail.execute_C_FSDSP].
  reflexivity.
Qed.

Lemma source_rvc_fsdsp_decode h :
  bv_extract 0 2 h = Z_to_bv 2 2 ->
  bv_extract 13 3 h = Z_to_bv 3 5 ->
  decode16 h = Some (I_FStore Fp64 rvc_x2 (bv_extract 2 5 h)
    (zext64 (rvc_stack_doubleword_memory_offset true h))).
Proof.
  intros Hq Hf.
  unfold decode16. rewrite Hq, Hf. cbn beta iota zeta.
  unfold rvc_stack_doubleword_memory_offset.
  reflexivity.
Qed.

Lemma sail_rvc_fsdsp_redirect_fp64 h :
  sail_rvc_fsdsp_redirect h =
    ST.STORE_FP (bv_zero_extend 12 (rvc_stack_doubleword_memory_offset true h),
      Sail.encdec_freg_backwards (bv_extract 2 5 h), ST.Regidx rvc_x2, 8).
Proof.
  unfold sail_rvc_fsdsp_redirect.
  replace (rvc_fp_doubleword_stack_store_uimm h)
    with (rvc_stack_doubleword_memory_uimm true h) by reflexivity.
  rewrite rvc_stack_doubleword_memory_offset_concat.
  reflexivity.
Qed.

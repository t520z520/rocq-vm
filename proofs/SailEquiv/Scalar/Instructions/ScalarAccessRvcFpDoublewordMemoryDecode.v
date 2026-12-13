(** * Generated C.FLDSP/C.FLD compressed decoder paths *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun Bitfield
  JumpAlignment RvcDecode RvcEquiv_MoreOps.
From RocqVMProofs.SailEquiv Require Import MemComposition
  ScalarAccessRvcStackDoublewordMemoryDecode ScalarAccessFpLoadExecution.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Definition rvc_fp_doubleword_stack_uimm (h : word16) : bv 6 :=
  bv_concat 6 (bv_concat 4 (bv_extract 2 3 h) (bv_extract 12 1 h))
    (bv_extract 5 2 h).

Definition sail_rvc_fldsp_instruction (h : word16) : ST.instruction :=
  ST.C_FLDSP (rvc_fp_doubleword_stack_uimm h,
    Sail.encdec_freg_backwards (bv_extract 7 5 h)).

Definition sail_rvc_fldsp_redirect (h : word16) : ST.instruction :=
  let imm := bv_zero_extend 12
    (@concat_vec 6 3 (rvc_fp_doubleword_stack_uimm h) ('b"000")) in
  ST.LOAD_FP (imm, ST.Regidx rvc_x2,
    Sail.encdec_freg_backwards (bv_extract 7 5 h), 8).

Definition rvc_fp_doubleword_uimm (h : word16) : bv 5 :=
  bv_concat 5 (bv_extract 5 2 h) (bv_extract 10 3 h).

Definition sail_rvc_fld_instruction (h : word16) : ST.instruction :=
  ST.C_FLD (rvc_fp_doubleword_uimm h,
    Sail.encdec_creg_backwards (bv_extract 7 3 h),
    Sail.encdec_cfreg_backwards (bv_extract 2 3 h)).

Definition sail_rvc_fld_redirect (h : word16) : ST.instruction :=
  let imm := bv_zero_extend 12 (@concat_vec 5 3 (rvc_fp_doubleword_uimm h) ('b"000")) in
  ST.LOAD_FP (imm,
    ST.Regidx (rvc_reg (bv_extract 7 3 h)),
    Sail.cfregidx_to_fregidx (Sail.encdec_cfreg_backwards (bv_extract 2 3 h)), 8).

Local Ltac solve_half_slice :=
  unfold subrange_vec_dec;
  rewrite autocast_refl;
  unfold to_word_idx;
  rewrite MachineWord.cast_idx_refl;
  reflexivity.

Local Lemma rvc_funct3_1_rejects_top4 h :
  bv_extract 13 3 h = Z_to_bv 3 1 ->
  eq_vec (@subrange_vec_dec 16 h 15 12) ('b"1000") = false.
Proof.
  intro Hf.
  assert (Hs : @subrange_vec_dec 16 h 15 12 = bv_extract 12 4 h) by solve_half_slice.
  rewrite Hs. apply eq_vec_false_iff. intro Heq.
  pose proof (f_equal (bv_extract 1 3) Heq) as Htop.
  pose proof (MemComposition.bv_extract_extract 1 3 12 4 16 h ltac:(lia)) as Hextract.
  change (bv_extract 1 3 (bv_extract 12 4 h) = bv_extract 13 3 h) in Hextract.
  assert (Htop2 : bv_extract 13 3 h = bv_extract 1 3 ('b"1000" : bv 4)).
  { transitivity (bv_extract 1 3 (bv_extract 12 4 h));
      [symmetry; exact Hextract | exact Htop]. }
  rewrite Hf in Htop2. discriminate.
Qed.

Local Lemma rvc_funct3_1_rejects_top4_9 h :
  bv_extract 13 3 h = Z_to_bv 3 1 ->
  eq_vec (@subrange_vec_dec 16 h 15 12) ('b"1001") = false.
Proof.
  intro Hf.
  assert (Hs : @subrange_vec_dec 16 h 15 12 = bv_extract 12 4 h) by solve_half_slice.
  rewrite Hs. apply eq_vec_false_iff. intro Heq.
  pose proof (f_equal (bv_extract 1 3) Heq) as Htop.
  pose proof (MemComposition.bv_extract_extract 1 3 12 4 16 h ltac:(lia)) as Hextract.
  change (bv_extract 1 3 (bv_extract 12 4 h) = bv_extract 13 3 h) in Hextract.
  assert (Htop2 : bv_extract 13 3 h = bv_extract 1 3 ('b"1001" : bv 4)).
  { transitivity (bv_extract 1 3 (bv_extract 12 4 h));
      [symmetry; exact Hextract | exact Htop]. }
  rewrite Hf in Htop2. discriminate.
Qed.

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

Local Ltac run_stack_memory_decode_prefix Hnop Haddi16sp :=
  repeat reduce_word_test;
  rewrite !Bool.andb_false_r, !Bool.andb_true_r;
  cbn beta iota zeta;
  rewrite RvcEquiv_MoreOps.skip_ntl;
  repeat first [run_return | eapply sail_run_bind; [exact Hnop | cbn beta iota zeta]];
  rewrite RvcEquiv_MoreOps.addi16sp_imm6_slice;
  eapply sail_run_bind; [exact Haddi16sp | cbn beta iota zeta];
  repeat first [run_return | eapply sail_run_bind; [exact Hnop | cbn beta iota zeta]].

Lemma sail_decode_rvc_fldsp_runs_with_guard fallback s h :
  sail_misa_c_enabled s ->
  (exists tzcd, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_Zcd) s true s tzcd) ->
  bv_extract 0 2 h = Z_to_bv 2 2 ->
  bv_extract 13 3 h = Z_to_bv 3 1 ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (sail_rvc_fldsp_instruction h) s tr.
Proof.
  intros Hc [tzcd Hzcd] Hq Hf.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hnop].
  destruct (sail_run_and_boolM_zca_right fallback s Hc) as [tz Hzca].
  destruct (sail_nested_zca_rejects fallback s
    (@neq_vec 6 (rvc_addi16sp_imm6 h) ('b"000000")) Hc) as [tx Haddi16sp].
  assert (Hs_q : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 2)
    by now rewrite sail_half_low2.
  assert (Hs_f : @subrange_vec_dec 16 h 15 13 = Z_to_bv 3 1)
    by now rewrite sail_half_funct3.
  assert (Hs_imm0 : @subrange_vec_dec 16 h 6 5 = bv_extract 5 2 h)
    by solve_half_slice.
  assert (Hs_imm1 : @subrange_vec_dec 16 h 12 12 = bv_extract 12 1 h)
    by solve_half_slice.
  assert (Hs_imm2 : @subrange_vec_dec 16 h 4 2 = bv_extract 2 3 h)
    by solve_half_slice.
  assert (Hs_rd : @subrange_vec_dec 16 h 11 7 = bv_extract 7 5 h)
    by solve_half_slice.
  assert (Hmatch : Sail.encdec_freg_backwards_matches
    (@subrange_vec_dec 16 h 11 7) = true) by reflexivity.
  unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  cbn beta zeta. eexists. rewrite !Hs_q, !Hs_f, !Hmatch.
  run_stack_memory_decode_prefix Hnop Haddi16sp.
  assert (Hjr : eq_vec (@subrange_vec_dec 16 h 15 12)
    (MachineWord.N_to_word (MachineWord.Z_idx 4) (HexString.Raw.to_N "8" 0)) = false).
  { assert (Hliteral : MachineWord.N_to_word (MachineWord.Z_idx 4)
      (HexString.Raw.to_N "8" 0) = ('b"1000" : bv 4)) by reflexivity.
    rewrite Hliteral. apply rvc_funct3_1_rejects_top4. exact Hf. }
  assert (Hjalr : eq_vec (@subrange_vec_dec 16 h 15 12)
    (MachineWord.N_to_word (MachineWord.Z_idx 4) (HexString.Raw.to_N "9" 0)) = false).
  { assert (Hliteral : MachineWord.N_to_word (MachineWord.Z_idx 4)
      (HexString.Raw.to_N "9" 0) = ('b"1001" : bv 4)) by reflexivity.
    rewrite Hliteral. apply rvc_funct3_1_rejects_top4_9. exact Hf. }
  assert (Hjr_lit : eq_vec (@subrange_vec_dec 16 h 15 12) ('b"1000") = false).
  { apply rvc_funct3_1_rejects_top4. exact Hf. }
  assert (Hjalr_lit : eq_vec (@subrange_vec_dec 16 h 15 12) ('b"1001") = false).
  { apply rvc_funct3_1_rejects_top4_9. exact Hf. }
  assert (Hnot_zcb : eq_vec (@subrange_vec_dec 16 h 15 10) ('b"100111") = false).
  { assert (Hslice : @subrange_vec_dec 16 h 15 10 = bv_extract 10 6 h) by solve_half_slice.
    rewrite Hslice. apply eq_vec_false_iff. intro Heq.
    pose proof (f_equal (bv_extract 3 3) Heq) as Htop.
    pose proof (MemComposition.bv_extract_extract 3 3 10 6 16 h ltac:(lia)) as Hextract.
    change (bv_extract 3 3 (bv_extract 10 6 h) = bv_extract 13 3 h) in Hextract.
    assert (Htop2 : bv_extract 13 3 h = bv_extract 3 3 ('b"100111" : bv 6)).
    { transitivity (bv_extract 3 3 (bv_extract 10 6 h));
        [symmetry; exact Hextract | exact Htop]. }
    rewrite Hf in Htop2.
    discriminate. }
  assert (Hebreak : eq_vec h
    (MachineWord.N_to_word (MachineWord.Z_idx 16) (HexString.Raw.to_N "9002" 0)) = false).
  { apply eq_vec_false_iff. intro Heq.
    pose proof (f_equal (bv_extract 13 3) Heq) as Hslice.
    assert (Hconstant : bv_extract 13 3
      (MachineWord.N_to_word (MachineWord.Z_idx 16) (HexString.Raw.to_N "9002" 0))
        = Z_to_bv 3 4) by reflexivity.
    rewrite Hconstant, Hf in Hslice. discriminate. }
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
          rewrite Hebreak, !Hnot_zcb.
          cbn beta iota zeta.
          eapply sail_run_bind.
          -- exact Hnop.
          -- cbn beta iota zeta.
             repeat (eapply sail_run_bind; [apply SailRunRet | cbn beta iota zeta]).
             cbn beta iota zeta.
             eapply sail_run_bind.
             ++ eapply sail_run_bind; [exact Hzcd | cbn beta iota zeta; apply SailRunRet].
             ++ cbn beta iota zeta. rewrite Hs_imm0, Hs_imm1, Hs_imm2, Hs_rd.
                apply SailRunRet.
Qed.

Lemma sail_rvc_fldsp_execute_as h :
  Sail.execute (sail_rvc_fldsp_instruction h) =
    ST.returnM (ST.ExecuteAs (sail_rvc_fldsp_redirect h)).
Proof. reflexivity. Qed.

Lemma sail_rvc_fld_execute_as h :
  Sail.execute (sail_rvc_fld_instruction h) =
    ST.returnM (ST.ExecuteAs (sail_rvc_fld_redirect h)).
Proof.
  unfold sail_rvc_fld_instruction, sail_rvc_fld_redirect.
  cbn [Sail.execute].
  unfold Sail.execute_C_FLD.
  change (Sail.encdec_creg_backwards (bv_extract 7 3 h)) with (ST.Cregidx (bv_extract 7 3 h)).
  rewrite sail_creg2reg_rvc_reg.
  reflexivity.
Qed.

Lemma sail_zcd_enabled_runs fallback s :
  sail_misa_c_enabled s ->
  (exists trace, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_D) s true s trace) ->
  exists trace, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_Zcd) s true s trace.
Proof.
  intros Hc (t_d & Hd).
  destruct (sail_zca_check_runs fallback s Hc) as (t_zca & Hzca).
  assert (HC : exists trace, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_C) s true s trace).
  { eexists. unfold Sail.currentlyEnabled.
    econstructor; [reflexivity |].
    cbn beta iota zeta.
    unfold sail_misa_c_enabled, SailPostlude.sail_misa_reg in Hc.
    rewrite Hc. constructor. }
  destruct HC as (t_c & Hrun_c).
  assert (Horc : sail_run (with_registers fallback)
    (ST.Defs.or_boolM (Sail.currentlyEnabled ST.Ext_C) (ST.returnM false)) s true s t_c).
  { rewrite <- (app_nil_r t_c).
    unfold ST.Defs.or_boolM.
    eapply sail_run_bind; [exact Hrun_c|constructor]. }
  exists (t_d ++ t_zca ++ t_c).
  change (sail_run (with_registers fallback)
    (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_D)
      (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Zca)
        (ST.Defs.or_boolM (Sail.currentlyEnabled ST.Ext_C) (ST.returnM false))))
    s true s (t_d ++ t_zca ++ t_c)).
  unfold ST.Defs.and_boolM at 1.
  eapply sail_run_bind; [exact Hd|].
  cbn beta iota. unfold ST.Defs.and_boolM.
  eapply sail_run_bind; [exact Hzca|exact Horc].
Qed.

Lemma source_rvc_fldsp_decode h :
  bv_extract 0 2 h = Z_to_bv 2 2 ->
  bv_extract 13 3 h = Z_to_bv 3 1 ->
  decode16 h = Some (I_FLoad Fp64 (bv_extract 7 5 h) rvc_x2
    (sext64 (bv_zero_extend 12
      (@concat_vec 6 3 (rvc_fp_doubleword_stack_uimm h) ('b"000"))))).
Proof.
  intros Hq Hf.
  change (rvc_fp_doubleword_stack_uimm h) with (rvc_stack_doubleword_memory_uimm false h).
  rewrite rvc_stack_doubleword_memory_offset_concat, rvc_stack_doubleword_memory_sign_extended_offset.
  unfold decode16. rewrite Hq, Hf. reflexivity.
Qed.

Lemma sail_rvc_fldsp_redirect_fp64 h :
  sail_rvc_fldsp_redirect h = scalar_sail_fp_load Fp64
    (bv_zero_extend 12 (@concat_vec 6 3 (rvc_fp_doubleword_stack_uimm h) ('b"000")))
    rvc_x2 (bv_extract 7 5 h).
Proof. reflexivity. Qed.

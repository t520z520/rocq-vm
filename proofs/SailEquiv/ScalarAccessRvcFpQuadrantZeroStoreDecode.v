(** * Generated C.FSD quadrant-zero decoder path *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun Bitfield
  JumpAlignment RvcDecode RvcEquiv_MoreOps MemComposition.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpDoublewordMemoryDecode
  ScalarAccessFpStoreExecution.

Open Scope Z_scope.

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

Definition rvc_fp_quadrant_zero_store_uimm (h : word16) : bv 5 :=
  bv_concat 5 (bv_extract 5 2 h) (bv_extract 10 3 h).

Definition sail_rvc_fsd_instruction (h : word16) : ST.instruction :=
  ST.C_FSD (rvc_fp_quadrant_zero_store_uimm h,
    Sail.encdec_creg_backwards (bv_extract 7 3 h),
    Sail.encdec_cfreg_backwards (bv_extract 2 3 h)).

Definition sail_rvc_fsd_redirect (h : word16) : ST.instruction :=
  let imm := bv_zero_extend 12
    (@concat_vec 5 3 (rvc_fp_quadrant_zero_store_uimm h) ('b"000")) in
  ST.STORE_FP (imm, Sail.cfregidx_to_fregidx
    (Sail.encdec_cfreg_backwards (bv_extract 2 3 h)),
    Sail.creg2reg_idx (Sail.encdec_creg_backwards (bv_extract 7 3 h)), 8).

Local Lemma rvc_funct3_1_rejects_top4 h :
  bv_extract 13 3 h = Z_to_bv 3 5 ->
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
  bv_extract 13 3 h = Z_to_bv 3 5 ->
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

Local Lemma rvc_funct3_1_rejects_top6 h (p : bv 6) :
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
  rewrite Hf in Hextract.
  assert (bv_extract 3 3 p = Z_to_bv 3 5) by congruence.
  contradiction.
Qed.

Lemma sail_decode_rvc_fsd_runs_with_guard fallback s h :
  sail_misa_c_enabled s ->
  (exists tzcd, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_Zcd) s true s tzcd) ->
  bv_extract 0 2 h = Z_to_bv 2 0 ->
  bv_extract 13 3 h = Z_to_bv 3 5 ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (sail_rvc_fsd_instruction h) s tr.
Proof.
  intros Hc [tzcd Hzcd] Hq Hf.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hnop].
  destruct (sail_zca_check_runs fallback s Hc) as [tz Hzca].
  destruct (sail_nested_zca_rejects fallback s
    (@neq_vec 6
      (@concat_vec 5 1
        (@concat_vec 4 1
          (@concat_vec 3 1
            (@concat_vec 1 2 (@subrange_vec_dec 16 h 12 12)
              (@subrange_vec_dec 16 h 4 3))
            (@subrange_vec_dec 16 h 5 5))
          (@subrange_vec_dec 16 h 2 2))
        (@subrange_vec_dec 16 h 6 6))
      ('b"000000")) Hc) as [taddi4spn Hadd4spn].
  assert (Hs_q : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 0)
    by now rewrite sail_half_low2.
  assert (Hs_f : @subrange_vec_dec 16 h 15 13 = Z_to_bv 3 5)
    by now rewrite sail_half_funct3.
  assert (Hs_imm0 : @subrange_vec_dec 16 h 6 5 = bv_extract 5 2 h)
    by solve_half_slice.
  assert (Hs_imm1 : @subrange_vec_dec 16 h 12 10 = bv_extract 10 3 h)
    by solve_half_slice.
  assert (Hs_rs1 : @subrange_vec_dec 16 h 9 7 = bv_extract 7 3 h)
    by solve_half_slice.
  assert (Hs_rd : @subrange_vec_dec 16 h 4 2 = bv_extract 2 3 h)
    by solve_half_slice.
  assert (Hmatch : Sail.encdec_creg_backwards_matches
    (@subrange_vec_dec 16 h 9 7) = true) by reflexivity.
  assert (Hjr : eq_vec (@subrange_vec_dec 16 h 15 12)
    (MachineWord.N_to_word (MachineWord.Z_idx 4) (HexString.Raw.to_N "8" 0)) = false).
  { assert (Hl : MachineWord.N_to_word (MachineWord.Z_idx 4)
      (HexString.Raw.to_N "8" 0) = ('b"1000" : bv 4)) by reflexivity.
    rewrite Hl. apply rvc_funct3_1_rejects_top4. exact Hf. }
  assert (Hjalr : eq_vec (@subrange_vec_dec 16 h 15 12)
    (MachineWord.N_to_word (MachineWord.Z_idx 4) (HexString.Raw.to_N "9" 0)) = false).
  { assert (Hl : MachineWord.N_to_word (MachineWord.Z_idx 4)
      (HexString.Raw.to_N "9" 0) = ('b"1001" : bv 4)) by reflexivity.
    rewrite Hl. apply rvc_funct3_1_rejects_top4_9. exact Hf. }
  assert (Hebreak : eq_vec h
    (MachineWord.N_to_word (MachineWord.Z_idx 16) (HexString.Raw.to_N "9002" 0)) = false).
  { apply eq_vec_false_iff. intro Heq.
    pose proof (f_equal (bv_extract 13 3) Heq) as Hslice.
    assert (Hconstant : bv_extract 13 3
      (MachineWord.N_to_word (MachineWord.Z_idx 16) (HexString.Raw.to_N "9002" 0))
        = Z_to_bv 3 4) by reflexivity.
    rewrite Hconstant, Hf in Hslice. discriminate. }
  unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  cbn beta zeta. eexists. rewrite Hs_q, Hs_f.
  repeat reduce_word_test.
  rewrite !Bool.andb_false_r, !Bool.andb_true_r.
  cbn beta iota zeta.
  run_return.
  eapply sail_run_bind; [exact Hnop | cbn beta iota zeta].
  repeat run_return.
  cbn beta iota zeta.
  eapply sail_run_bind.
  - exact Hadd4spn.
  - cbn beta iota zeta.
    repeat (eapply sail_run_bind; [apply SailRunRet | cbn beta iota zeta]).
    eapply sail_run_bind; [exact Hnop | cbn beta iota zeta].
    repeat (eapply sail_run_bind; [apply SailRunRet | cbn beta iota zeta]).
    rewrite Hjr. cbn beta iota zeta.
    rewrite Bool.andb_false_r. cbn beta iota zeta.
    repeat (eapply sail_run_bind; [apply SailRunRet | cbn beta iota zeta]).
    rewrite Hjalr. rewrite !Bool.andb_false_l, !Bool.andb_false_r. cbn beta iota zeta.
    repeat (eapply sail_run_bind; [apply SailRunRet | cbn beta iota zeta]).
    rewrite Hebreak. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hnop | cbn beta iota zeta].
    repeat (eapply sail_run_bind; [apply SailRunRet | cbn beta iota zeta]).
    repeat match goal with
    | |- context [eq_vec (@subrange_vec_dec 16 h 15 10) ?p] =>
      let Hbad := fresh "Hbad" in
      assert (Hbad : eq_vec (@subrange_vec_dec 16 h 15 10) p = false) by
        (apply rvc_funct3_1_rejects_top6; [exact Hf | vm_compute; discriminate]);
      rewrite Hbad
    end.
    rewrite !Bool.andb_false_r. cbn beta iota zeta.
    repeat (eapply sail_run_bind; [apply SailRunRet | cbn beta iota zeta]).
    rewrite Hmatch. cbn beta iota zeta.
    eapply sail_run_bind.
    + eapply sail_run_bind; [exact Hzcd | cbn beta iota zeta; apply SailRunRet].
    + cbn beta iota zeta. rewrite Hs_imm0, Hs_imm1, Hs_rs1, Hs_rd. apply SailRunRet.
Qed.

Lemma sail_rvc_fsd_execute_as h :
  Sail.execute (sail_rvc_fsd_instruction h) =
    ST.returnM (ST.ExecuteAs (sail_rvc_fsd_redirect h)).
Proof.
  unfold sail_rvc_fsd_instruction, sail_rvc_fsd_redirect.
  cbv beta iota zeta delta [Sail.execute_C_FSD].
  reflexivity.
Qed.

Lemma source_rvc_fsd_decode h :
  bv_extract 0 2 h = Z_to_bv 2 0 ->
  bv_extract 13 3 h = Z_to_bv 3 5 ->
  decode16 h = Some (I_FStore Fp64 (rvc_reg (bv_extract 7 3 h))
    (rvc_reg (bv_extract 2 3 h))
    (zext64 (bv_concat 8 (bv_extract 5 2 h)
      (bv_concat 6 (bv_extract 10 3 h) (Z_to_bv 3 0))))).
Proof.
  intros Hq Hf.
  unfold decode16. rewrite Hq, Hf. cbn. reflexivity.
Qed.

Lemma sail_rvc_fsd_redirect_fp64 h :
  sail_rvc_fsd_redirect h =
    ST.STORE_FP
      (bv_zero_extend 12 (@concat_vec 5 3
        (rvc_fp_quadrant_zero_store_uimm h) ('b"000")),
       Sail.cfregidx_to_fregidx (Sail.encdec_cfreg_backwards (bv_extract 2 3 h)),
       Sail.creg2reg_idx (Sail.encdec_creg_backwards (bv_extract 7 3 h)), 8).
Proof.
  unfold sail_rvc_fsd_redirect.
  cbn beta iota zeta.
  reflexivity.
Qed.

(** * Generated compressed floating-point memory decoding with FS off *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Decode Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun Bitfield
  JumpAlignment RvcDecode RvcEquiv_MoreOps MemComposition.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpDoublewordMemoryDecode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessFpLoadExecution
  ScalarAccessFpDisabledGuard ScalarAccessRvcStackDoublewordMemoryDecode
  HartStateEquiv PCBridge.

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

Local Lemma rvc_rejects_top4 h (f : bv 3) (p : bv 4) :
  bv_extract 13 3 h = f ->
  bv_extract 1 3 p <> f ->
  eq_vec (@subrange_vec_dec 16 h 15 12) p = false.
Proof.
  intros Hf Hneq.
  assert (Hs : @subrange_vec_dec 16 h 15 12 = bv_extract 12 4 h) by solve_half_slice.
  rewrite Hs. apply eq_vec_false_iff. intro Heq.
  pose proof (f_equal (bv_extract 1 3) Heq) as Htop.
  pose proof (MemComposition.bv_extract_extract 1 3 12 4 16 h ltac:(lia)) as Hextract.
  change (bv_extract 1 3 (bv_extract 12 4 h) = bv_extract 13 3 h) in Hextract.
  congruence.
Qed.

Local Lemma rvc_rejects_top6 h (f : bv 3) (p : bv 6) :
  bv_extract 13 3 h = f ->
  bv_extract 3 3 p <> f ->
  eq_vec (@subrange_vec_dec 16 h 15 10) p = false.
Proof.
  intros Hf Hneq.
  assert (Hs : @subrange_vec_dec 16 h 15 10 = bv_extract 10 6 h) by solve_half_slice.
  rewrite Hs. apply eq_vec_false_iff. intro Heq.
  pose proof (f_equal (bv_extract 3 3) Heq) as Htop.
  pose proof (MemComposition.bv_extract_extract 3 3 10 6 16 h ltac:(lia)) as Hextract.
  change (bv_extract 3 3 (bv_extract 10 6 h) = bv_extract 13 3 h) in Hextract.
  rewrite Hf in Hextract.
  assert (bv_extract 3 3 p = f) by congruence.
  contradiction.
Qed.

Lemma sail_decode_rvc_fp_quadrant_zero_disabled_runs fallback s h :
  sail_misa_c_enabled s ->
  (exists tzcd, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_Zcd) s false s tzcd) ->
  bv_extract 0 2 h = Z_to_bv 2 0 ->
  (bv_extract 13 3 h = Z_to_bv 3 1 \/ bv_extract 13 3 h = Z_to_bv 3 5) ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (ST.C_ILLEGAL h) s tr.
Proof.
  intros Hc [tzcd Hzcd] Hq Hfunct3.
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
  assert (Hmatch : Sail.encdec_creg_backwards_matches
    (@subrange_vec_dec 16 h 9 7) = true) by reflexivity.
  assert (Hjr : eq_vec (@subrange_vec_dec 16 h 15 12)
    (MachineWord.N_to_word (MachineWord.Z_idx 4) (HexString.Raw.to_N "8" 0)) = false).
  { assert (Hl : MachineWord.N_to_word (MachineWord.Z_idx 4)
      (HexString.Raw.to_N "8" 0) = ('b"1000" : bv 4)) by reflexivity.
    rewrite Hl. destruct Hfunct3 as [Hf | Hf]; eapply rvc_rejects_top4; solve [exact Hf | discriminate]. }
  assert (Hjalr : eq_vec (@subrange_vec_dec 16 h 15 12)
    (MachineWord.N_to_word (MachineWord.Z_idx 4) (HexString.Raw.to_N "9" 0)) = false).
  { assert (Hl : MachineWord.N_to_word (MachineWord.Z_idx 4)
      (HexString.Raw.to_N "9" 0) = ('b"1001" : bv 4)) by reflexivity.
    rewrite Hl. destruct Hfunct3 as [Hf | Hf]; eapply rvc_rejects_top4; solve [exact Hf | discriminate]. }
  assert (Hebreak : eq_vec h
    (MachineWord.N_to_word (MachineWord.Z_idx 16) (HexString.Raw.to_N "9002" 0)) = false).
  { apply eq_vec_false_iff. intro Heq.
    pose proof (f_equal (bv_extract 13 3) Heq) as Hslice.
    assert (Hconstant : bv_extract 13 3
      (MachineWord.N_to_word (MachineWord.Z_idx 16) (HexString.Raw.to_N "9002" 0))
        = Z_to_bv 3 4) by reflexivity.
    destruct Hfunct3 as [Hf | Hf]; rewrite Hconstant, Hf in Hslice; discriminate. }
  destruct Hfunct3 as [Hf | Hf].
  all: pose proof Hf as Hs_f.
  all: rewrite <- sail_half_funct3 in Hs_f.
  all: unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  all: cbn beta zeta; eexists; rewrite Hs_q, Hs_f.
  all: repeat reduce_word_test.
  all: rewrite !Bool.andb_false_r, !Bool.andb_true_r; cbn beta iota zeta.
  all: run_return.
  all: eapply sail_run_bind; [exact Hnop | cbn beta iota zeta].
  all: repeat run_return.
  all: eapply sail_run_bind; [exact Hadd4spn | cbn beta iota zeta].
  all: repeat run_return.
  all: eapply sail_run_bind; [exact Hnop | cbn beta iota zeta].
  all: repeat run_return.
  all: rewrite Hjr; cbn beta iota zeta; rewrite Bool.andb_false_r; cbn beta iota zeta.
  all: repeat run_return.
  all: rewrite Hjalr, !Bool.andb_false_l, !Bool.andb_false_r; cbn beta iota zeta.
  all: repeat run_return.
  all: rewrite Hebreak; cbn beta iota zeta.
  all: eapply sail_run_bind; [exact Hnop | cbn beta iota zeta].
  all: repeat run_return.
  all: repeat match goal with
    | |- context [eq_vec (@subrange_vec_dec 16 ?half 15 10) ?p] =>
      let Hbad := fresh "Hbad" in
      assert (Hbad : eq_vec (@subrange_vec_dec 16 half 15 10) p = false) by
        (eapply rvc_rejects_top6; [exact Hf | vm_compute; discriminate]);
      rewrite Hbad
    end.
  all: rewrite !Bool.andb_false_r; cbn beta iota zeta.
  all: repeat run_return.
  all: rewrite Hmatch; cbn beta iota zeta.
  all: eapply sail_run_bind;
    [eapply sail_run_bind; [exact Hzcd | cbn beta iota zeta; apply SailRunRet]
    | cbn beta iota zeta].
  all: repeat run_return.
  all: apply SailRunRet.
Qed.


Lemma sail_rvc_zcd_disabled_before_nextpc fallback h s pc :
  R_hart h (put_sail_nextpc s pc) ->
  fp_enabled (hart_csr h) = false ->
  exists trace, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_Zcd) s false s trace.
Proof.
  intros Hrel Hdisabled.
  destruct (scalar_sail_fp_memory_width_disabled_before_nextpc
    fallback h s pc 8 Hrel Hdisabled (or_intror eq_refl)) as (td & Hd).
  change (sail_run (with_registers fallback) (Sail.currentlyEnabled ST.Ext_D)
    s false s td) in Hd.
  exists (td ++ nil).
  change (sail_run (with_registers fallback)
    (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_D)
      (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Zca)
        (ST.Defs.or_boolM (Sail.currentlyEnabled ST.Ext_C) (ST.returnM false))))
    s false s (td ++ nil)).
  unfold ST.Defs.and_boolM at 1.
  eapply sail_run_bind; [exact Hd|apply SailRunRet].
Qed.

Local Ltac run_stack_memory_decode_prefix Hnop Haddi16sp :=
  repeat reduce_word_test;
  rewrite !Bool.andb_false_r, !Bool.andb_true_r;
  cbn beta iota zeta;
  rewrite RvcEquiv_MoreOps.skip_ntl;
  repeat first [run_return | eapply sail_run_bind; [exact Hnop | cbn beta iota zeta]];
  rewrite RvcEquiv_MoreOps.addi16sp_imm6_slice;
  eapply sail_run_bind; [exact Haddi16sp | cbn beta iota zeta];
  repeat first [run_return | eapply sail_run_bind; [exact Hnop | cbn beta iota zeta]].

Lemma sail_decode_rvc_fp_stack_disabled_runs fallback s h :
  sail_misa_c_enabled s ->
  (exists tzcd, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_Zcd) s false s tzcd) ->
  bv_extract 0 2 h = Z_to_bv 2 2 ->
  (bv_extract 13 3 h = Z_to_bv 3 1 \/ bv_extract 13 3 h = Z_to_bv 3 5) ->
  exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed h)
    s (ST.C_ILLEGAL h) s tr.
Proof.
  intros Hc [tzcd Hzcd] Hq Hfunct3.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [tn Hnop].
  destruct (sail_run_and_boolM_zca_right fallback s Hc) as [tz Hzca].
  destruct (sail_nested_zca_rejects fallback s
    (@neq_vec 6 (rvc_addi16sp_imm6 h) ('b"000000")) Hc) as [tx Haddi16sp].
  assert (Hs_q : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 2)
    by now rewrite sail_half_low2.
  assert (Hjr : eq_vec (@subrange_vec_dec 16 h 15 12)
    (MachineWord.N_to_word (MachineWord.Z_idx 4) (HexString.Raw.to_N "8" 0)) = false).
  { assert (Hliteral : MachineWord.N_to_word (MachineWord.Z_idx 4)
      (HexString.Raw.to_N "8" 0) = ('b"1000" : bv 4)) by reflexivity.
    rewrite Hliteral. destruct Hfunct3 as [Hf | Hf]; eapply rvc_rejects_top4; solve [exact Hf | discriminate]. }
  assert (Hjalr : eq_vec (@subrange_vec_dec 16 h 15 12)
    (MachineWord.N_to_word (MachineWord.Z_idx 4) (HexString.Raw.to_N "9" 0)) = false).
  { assert (Hliteral : MachineWord.N_to_word (MachineWord.Z_idx 4)
      (HexString.Raw.to_N "9" 0) = ('b"1001" : bv 4)) by reflexivity.
    rewrite Hliteral. destruct Hfunct3 as [Hf | Hf]; eapply rvc_rejects_top4; solve [exact Hf | discriminate]. }
  assert (Hjr_lit : eq_vec (@subrange_vec_dec 16 h 15 12) ('b"1000") = false).
  { destruct Hfunct3 as [Hf | Hf]; eapply rvc_rejects_top4; solve [exact Hf | discriminate]. }
  assert (Hjalr_lit : eq_vec (@subrange_vec_dec 16 h 15 12) ('b"1001") = false).
  { destruct Hfunct3 as [Hf | Hf]; eapply rvc_rejects_top4; solve [exact Hf | discriminate]. }
  assert (Hnot_zcb : eq_vec (@subrange_vec_dec 16 h 15 10) ('b"100111") = false).
  { destruct Hfunct3 as [Hf | Hf]; eapply rvc_rejects_top6;
      solve [exact Hf | discriminate]. }
  assert (Hebreak : eq_vec h
    (MachineWord.N_to_word (MachineWord.Z_idx 16) (HexString.Raw.to_N "9002" 0)) = false).
  { apply eq_vec_false_iff. intro Heq.
    pose proof (f_equal (bv_extract 13 3) Heq) as Hslice.
    assert (Hconstant : bv_extract 13 3
      (MachineWord.N_to_word (MachineWord.Z_idx 16) (HexString.Raw.to_N "9002" 0))
        = Z_to_bv 3 4) by reflexivity.
    destruct Hfunct3 as [Hf | Hf]; rewrite Hconstant, Hf in Hslice; discriminate. }
  destruct Hfunct3 as [Hf | Hf].
  all: pose proof Hf as Hs_f.
  all: rewrite <- sail_half_funct3 in Hs_f.
  all: unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  all: cbn beta zeta; eexists; rewrite !Hs_q, !Hs_f.
  all: repeat match goal with
    | |- context [Sail.encdec_freg_backwards_matches ?r] =>
      let Hmatch := fresh "Hmatch" in
      assert (Hmatch : Sail.encdec_freg_backwards_matches r = true) by reflexivity;
      rewrite Hmatch; clear Hmatch
    end.
  all: run_stack_memory_decode_prefix Hnop Haddi16sp.
  all: cbn beta iota zeta; rewrite Hjr, Bool.andb_false_l, Bool.andb_false_r;
    cbn beta iota zeta.
  all: run_return.
  all: rewrite Hjalr, Bool.andb_false_l, Bool.andb_false_r; cbn beta iota zeta.
  all: do 2 run_return.
  all: rewrite Hebreak, !Hnot_zcb; cbn beta iota zeta.
  all: eapply sail_run_bind; [exact Hnop | cbn beta iota zeta].
  all: repeat run_return.
  all: eapply sail_run_bind;
    [eapply sail_run_bind; [exact Hzcd | cbn beta iota zeta; apply SailRunRet]
    | cbn beta iota zeta].
  all: repeat run_return.
  all: apply SailRunRet.
Qed.

Lemma source_rvc_fp_memory_encoding (half : word16) ins :
  decode16 half = Some ins -> is_fp_instr ins = true ->
  (bv_extract 0 2 half = Z_to_bv 2 0 \/
   bv_extract 0 2 half = Z_to_bv 2 2) /\
  (bv_extract 13 3 half = Z_to_bv 3 1 \/
   bv_extract 13 3 half = Z_to_bv 3 5).
Proof.
  intros Hdecode Hfp.
  pose proof (bv_unsigned_in_range 2 (bv_extract 0 2 half)) as Hq.
  pose proof (bv_unsigned_in_range 3 (bv_extract 13 3 half)) as Hf.
  change (0 <= bv_unsigned (bv_extract 0 2 half) < 4) in Hq.
  change (0 <= bv_unsigned (bv_extract 13 3 half) < 8) in Hf.
  remember (bv_unsigned (bv_extract 0 2 half)) as quadrant eqn:Hquadrant.
  remember (bv_unsigned (bv_extract 13 3 half)) as funct3 eqn:Hfunct3.
  assert (Hquadrants : quadrant = 0 \/ quadrant = 1 \/ quadrant = 2 \/ quadrant = 3)
    by lia.
  assert (Hfuncts : funct3 = 0 \/ funct3 = 1 \/ funct3 = 2 \/ funct3 = 3 \/
    funct3 = 4 \/ funct3 = 5 \/ funct3 = 6 \/ funct3 = 7) by lia.
  unfold decode16 in Hdecode.
  rewrite <- Hquadrant, <- Hfunct3 in Hdecode.
  destruct Hquadrants as [-> | [-> | [-> | ->]]];
    destruct Hfuncts as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
    cbn beta iota zeta in Hdecode;
    repeat match type of Hdecode with
    | context [if ?c then _ else _] => destruct c eqn:? in Hdecode
    | context [bv_unsigned (bv_extract 10 2 ?word)] =>
        destruct (bv_unsigned (bv_extract 10 2 word)) as [|[[p|p|]|[p|p|]|]|n] in Hdecode;
        cbn beta iota zeta in Hdecode
    | context [bv_unsigned (bv_extract 5 2 ?word)] =>
        destruct (bv_unsigned (bv_extract 5 2 word)) as [|[[p|p|]|[p|p|]|]|n] in Hdecode;
        cbn beta iota zeta in Hdecode
    end;
    inversion Hdecode; subst; try discriminate;
    split; first [left; apply bv_eq; symmetry; assumption |
                  right; apply bv_eq; symmetry; assumption].
Qed.

Theorem sail_decode_rvc_fp_memory_disabled_before_nextpc fallback h s pc half ins :
  R_hart h (put_sail_nextpc s pc) ->
  fp_enabled (hart_csr h) = false ->
  sail_misa_c_enabled s ->
  decode16 half = Some ins -> is_fp_instr ins = true ->
  exists trace, sail_run (with_registers fallback)
    (Sail.ext_decode_compressed half) s (ST.C_ILLEGAL half) s trace.
Proof.
  intros Hrel Hdisabled HC Hdecode Hfp.
  pose proof (sail_rvc_zcd_disabled_before_nextpc fallback h s pc Hrel Hdisabled) as Hzcd.
  destruct (source_rvc_fp_memory_encoding half ins Hdecode Hfp)
    as ([Hq | Hq] & Hfunct3).
  - eapply sail_decode_rvc_fp_quadrant_zero_disabled_runs; eassumption.
  - eapply sail_decode_rvc_fp_stack_disabled_runs; eassumption.
Qed.

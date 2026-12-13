(** * Generated I2F decoder guards and candidate-arm runs *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude SailWordOps
  Bitfield MemComposition MulEquiv_DecodeFull ScalarAccessFpSignDecode
  ScalarAccessFpCvtF2I64Decode ScalarAccessFpCvtToFEncoding
  ScalarAccessFpCvtF2IEncoding ScalarAccessFpCvtF2IDecode
  ScalarAccessFpCvtToFState ScalarAccessFpBinaryDecode FloatEquiv_Cvt.

Import ListNotations.
Open Scope Z_scope.

(** The generated S-L/D-L decoder arms use XLEN >= 64. RV64 makes the
    additional check true; D-W/D-WU instead check validDoubleRegs on rd. *)
Lemma scalar_fp_i2f_xlen_at_least_64 : (Sail.xlen >=? 64) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma scalar_fp_i2f_valid_double_regs (rd : ST.fregidx) :
  Sail.validDoubleRegs 1 (vec_of_list_len [rd]) = true.
Proof. reflexivity. Qed.

Definition scalar_fp_i2f_s_w_guard : ST.M bool := Sail.haveSingleFPU tt.
Definition scalar_fp_i2f_s_l_guard : ST.M bool :=
  ST.Defs.and_boolM (Sail.haveSingleFPU tt) (ST.returnM (Sail.xlen >=? 64)).
Definition scalar_fp_i2f_d_w_guard (rd : ST.fregidx) : ST.M bool :=
  ST.Defs.and_boolM (Sail.haveDoubleFPU tt)
    (ST.returnM (Sail.validDoubleRegs 1 (vec_of_list_len [rd]))).
Definition scalar_fp_i2f_d_l_guard : ST.M bool :=
  ST.Defs.and_boolM (Sail.haveDoubleFPU tt) (ST.returnM (Sail.xlen >=? 64)).

Lemma scalar_fp_i2f_s_l_guard_run fallback s trace :
  sail_run (with_registers fallback) (Sail.haveSingleFPU tt) s true s trace ->
  exists guard_trace,
    sail_run (with_registers fallback) scalar_fp_i2f_s_l_guard s true s guard_trace.
Proof.
  intro H. unfold scalar_fp_i2f_s_l_guard, ST.Defs.and_boolM.
  rewrite scalar_fp_i2f_xlen_at_least_64. eexists.
  eapply sail_run_bind; [exact H|constructor].
Qed.

Lemma scalar_fp_i2f_d_w_guard_run fallback s rd trace :
  sail_run (with_registers fallback) (Sail.haveDoubleFPU tt) s true s trace ->
  exists guard_trace,
    sail_run (with_registers fallback) (scalar_fp_i2f_d_w_guard (ST.Fregidx rd))
      s true s guard_trace.
Proof.
  intro H. unfold scalar_fp_i2f_d_w_guard, ST.Defs.and_boolM.
  rewrite scalar_fp_i2f_valid_double_regs. eexists.
  eapply sail_run_bind; [exact H|constructor].
Qed.

Lemma scalar_fp_i2f_d_l_guard_run fallback s trace :
  sail_run (with_registers fallback) (Sail.haveDoubleFPU tt) s true s trace ->
  exists guard_trace,
    sail_run (with_registers fallback) scalar_fp_i2f_d_l_guard s true s guard_trace.
Proof.
  intro H. unfold scalar_fp_i2f_d_l_guard, ST.Defs.and_boolM.
  rewrite scalar_fp_i2f_xlen_at_least_64. eexists.
  eapply sail_run_bind; [exact H|constructor].
Qed.

Lemma scalar_i2f_rm_field fmt ifmt rm rd rs1 :
  Sail.encdec_rounding_mode_backwards
    (@subrange_vec_dec 32 (encode_fp_i2f fmt ifmt rm rd rs1) 14 12) = ST.returnM rm.
Proof.
  rewrite sail_slice_funct3.
  unfold encode_fp_i2f.
  (* [encode_fp_to_f_rm] is local to the precision decoder; reduce the
     public nested encoding directly. *)
  unfold encode_fp_to_f.
  rewrite (extract_concat_low 12%N 20%N) by lia.
  rewrite (extract_concat_low 5%N 15%N) by lia.
  rewrite (extract_concat_high 3%N 12%N) by lia.
  rewrite extract_all.
  apply fp_f2i_rounding_code_decode.
Qed.

Lemma scalar_i2f_rs1_field fmt ifmt rm rd rs1 :
  Sail.encdec_reg_backwards
    (@subrange_vec_dec 32 (encode_fp_i2f fmt ifmt rm rd rs1) 19 15) = ST.returnM (ST.Regidx rs1).
Proof.
  rewrite sail_slice_rs1. unfold encode_fp_i2f, encode_fp_to_f.
  rewrite (extract_concat_low 12%N 20%N) by lia.
  rewrite (extract_concat_high 5%N 15%N) by lia.
  rewrite extract_all.
  apply MulEquiv_DecodeFull.reg_decoding_id.
Qed.

Lemma scalar_i2f_rd_field fmt ifmt rm rd rs1 :
  Sail.encdec_freg_backwards
    (@subrange_vec_dec 32 (encode_fp_i2f fmt ifmt rm rd rs1) 11 7) = ST.Fregidx rd.
Proof.
  rewrite sail_slice_rd. unfold encode_fp_i2f, encode_fp_to_f.
  rewrite (extract_concat_low 12%N 20%N) by lia.
  rewrite (extract_concat_low 5%N 15%N) by lia.
  rewrite (extract_concat_low 3%N 12%N) by lia.
  rewrite (extract_concat_high 5%N 7%N) by lia.
  rewrite extract_all.
  reflexivity.
Qed.

(** One arm program for each source FP width. These preserve the generated
    decoder's register/RM prelude and isolate the width-specific guard. *)
Definition scalar_fp_i2f_s_candidate ifmt rm rd rs1 : ST.M (option ST.instruction) :=
  ST.Defs.bind (Sail.encdec_reg_backwards
    (@subrange_vec_dec 32 (encode_fp_i2f Fp32 ifmt rm rd rs1) 19 15))
  (fun rs1_dec => ST.Defs.bind (Sail.encdec_rounding_mode_backwards
    (@subrange_vec_dec 32 (encode_fp_i2f Fp32 ifmt rm rd rs1) 14 12))
  (fun rm_dec => ST.Defs.bind
    (match ifmt with
     | FmtI32 | FmtU32 => scalar_fp_i2f_s_w_guard
     | FmtI64 | FmtU64 => scalar_fp_i2f_s_l_guard
     end)
  (fun enabled => ST.returnM
    (if enabled then Some (ST.F_UN_RM_XF_TYPE_S
      (rs1_dec, rm_dec,
       Sail.encdec_freg_backwards
         (@subrange_vec_dec 32 (encode_fp_i2f Fp32 ifmt rm rd rs1) 11 7),
       vm_i2f_op_S ifmt)) else None)))).

Definition scalar_fp_i2f_d_candidate ifmt rm rd rs1 : ST.M (option ST.instruction) :=
  ST.Defs.bind (Sail.encdec_reg_backwards
    (@subrange_vec_dec 32 (encode_fp_i2f Fp64 ifmt rm rd rs1) 19 15))
  (fun rs1_dec => ST.Defs.bind (Sail.encdec_rounding_mode_backwards
    (@subrange_vec_dec 32 (encode_fp_i2f Fp64 ifmt rm rd rs1) 14 12))
  (fun rm_dec => ST.Defs.bind
    (match ifmt with
     | FmtI32 | FmtU32 => scalar_fp_i2f_d_w_guard
         (Sail.encdec_freg_backwards
           (@subrange_vec_dec 32 (encode_fp_i2f Fp64 ifmt rm rd rs1) 11 7))
     | FmtI64 | FmtU64 => scalar_fp_i2f_d_l_guard
     end)
  (fun enabled => ST.returnM
    (if enabled then Some (ST.F_UN_RM_XF_TYPE_D
      (rs1_dec, rm_dec,
       Sail.encdec_freg_backwards
         (@subrange_vec_dec 32 (encode_fp_i2f Fp64 ifmt rm rd rs1) 11 7),
       vm_i2f_op_D ifmt)) else None)))).

Theorem scalar_fp_i2f_s_candidate_runs fallback s ifmt rm rd rs1 tg guard_trace :
  sail_run (with_registers fallback)
    (match ifmt with
     | FmtI32 | FmtU32 => scalar_fp_i2f_s_w_guard
     | FmtI64 | FmtU64 => scalar_fp_i2f_s_l_guard
     end) s true tg guard_trace ->
  exists trace, sail_run (with_registers fallback)
    (scalar_fp_i2f_s_candidate ifmt rm rd rs1) s
    (Some (scalar_fp_i2f_sail_instr Fp32 ifmt rm rd rs1)) tg trace.
Proof.
  intro Hguard. unfold scalar_fp_i2f_s_candidate.
  rewrite scalar_i2f_rs1_field, scalar_i2f_rm_field, scalar_i2f_rd_field.
  destruct ifmt; cbn beta iota zeta.
  all: eexists; eapply sail_run_bind; [constructor|].
  all: eapply sail_run_bind; [constructor|].
  all: eapply sail_run_bind; [exact Hguard|].
  all: constructor.
Qed.

Theorem scalar_fp_i2f_d_candidate_runs fallback s ifmt rm rd rs1 tg guard_trace :
  sail_run (with_registers fallback)
    (match ifmt with
     | FmtI32 | FmtU32 => scalar_fp_i2f_d_w_guard (ST.Fregidx rd)
     | FmtI64 | FmtU64 => scalar_fp_i2f_d_l_guard
     end) s true tg guard_trace ->
  exists trace, sail_run (with_registers fallback)
    (scalar_fp_i2f_d_candidate ifmt rm rd rs1) s
    (Some (scalar_fp_i2f_sail_instr Fp64 ifmt rm rd rs1)) tg trace.
Proof.
  intro Hguard. unfold scalar_fp_i2f_d_candidate.
  rewrite scalar_i2f_rs1_field, scalar_i2f_rm_field, scalar_i2f_rd_field.
  destruct ifmt; cbn beta iota zeta.
  all: eexists; eapply sail_run_bind; [constructor|].
  all: eapply sail_run_bind; [constructor|].
  all: eapply sail_run_bind; [exact Hguard|].
  all: constructor.
Qed.

(** The common decoder prefix is selected by the fixed OP-FP opcode.  These
    local extraction facts expose only the instruction's fixed fields. *)
Lemma scalar_i2f_opcode fmt ifmt rm rd rs1 :
  bv_extract 0 7 (encode_fp_i2f fmt ifmt rm rd rs1) = Z_to_bv 7 0x53.
Proof.
  unfold encode_fp_i2f, encode_fp_to_f.
  rewrite (extract_concat_low 12%N 20%N) by lia.
  rewrite (extract_concat_low 5%N 15%N) by lia.
  rewrite (extract_concat_low 3%N 12%N) by lia.
  rewrite (extract_concat_low 5%N 7%N) by lia.
  apply extract_all.
Qed.

Lemma scalar_i2f_imm12 fmt ifmt rm rd rs1 :
  bv_extract 20 12 (encode_fp_i2f fmt ifmt rm rd rs1) =
    fp_to_f_imm12 (Z_to_bv 5 0x1A) fmt (fp_f2i_int_fmt ifmt).
Proof.
  unfold encode_fp_i2f, encode_fp_to_f.
  rewrite (extract_concat_high 12%N 20%N 12%N). apply extract_all.
Qed.

Lemma scalar_i2f_encoded_rm fmt ifmt rm rd rs1 :
  bv_extract 12 3 (encode_fp_i2f fmt ifmt rm rd rs1) =
    Sail.encdec_rounding_mode_forwards rm.
Proof.
  unfold encode_fp_i2f, encode_fp_to_f.
  rewrite (extract_concat_low 12%N 20%N) by lia.
  rewrite (extract_concat_low 5%N 15%N) by lia.
  rewrite (extract_concat_high 3%N 12%N) by lia.
  apply extract_all.
Qed.

Lemma scalar_i2f_encoded_rs1 fmt ifmt rm rd rs1 :
  bv_extract 15 5 (encode_fp_i2f fmt ifmt rm rd rs1) = rs1.
Proof.
  unfold encode_fp_i2f, encode_fp_to_f.
  rewrite (extract_concat_low 12%N 20%N) by lia.
  rewrite (extract_concat_high 5%N 15%N) by lia.
  apply extract_all.
Qed.

Lemma scalar_i2f_encoded_rd fmt ifmt rm rd rs1 :
  bv_extract 7 5 (encode_fp_i2f fmt ifmt rm rd rs1) = rd.
Proof.
  unfold encode_fp_i2f, encode_fp_to_f.
  rewrite (extract_concat_low 12%N 20%N) by lia.
  rewrite (extract_concat_low 5%N 15%N) by lia.
  rewrite (extract_concat_low 3%N 12%N) by lia.
  rewrite (extract_concat_high 5%N 7%N) by lia.
  apply extract_all.
Qed.

Lemma scalar_i2f_word_opcode_mismatch (word literal : word32) :
  bv_extract 0 7 word = Z_to_bv 7 0x53 ->
  bv_extract 0 7 literal <> Z_to_bv 7 0x53 ->
  @eq_vec 32 word literal = false.
Proof. intros Hop Hlit. apply eq_vec_false_iff. intros ->. contradiction. Qed.

Ltac scalar_i2f_disjoint w off width lit field fieldwidth field_eq :=
  let lo := eval compute in (N.max off field) in
  let hi := eval compute in (N.min (off + width)%N (field + fieldwidth)%N) in
  let len := eval compute in (hi - lo)%N in
  lazymatch len with N0 => fail 0 | _ => idtac end;
  let shift := eval compute in (lo - off)%N in
  let fld_shift := eval compute in (lo - field)%N in
  apply (fp_decoder_slice_mismatch w off width shift len lit ltac:(lia));
  let H := fresh "Hcandidate" in intro H;
  change (bv_extract lo len w = bv_extract shift len lit) in H;
  let Hfield := fresh "Hfield" in
  pose proof (MemComposition.bv_extract_extract fld_shift len field fieldwidth 32 w
    ltac:(lia)) as Hfield;
  change (bv_extract fld_shift len (bv_extract field fieldwidth w) =
    bv_extract lo len w) in Hfield;
  rewrite <- Hfield, field_eq in H;
  apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H.

Ltac scalar_i2f_reject_slice w off width lit :=
  first [scalar_i2f_disjoint w off width lit 0%N 7%N scalar_i2f_opcode
        | scalar_i2f_disjoint w off width lit 20%N 12%N scalar_i2f_imm12].

Ltac scalar_i2f_false_test opcode :=
  first
  [ solve [rewrite (sail_low7 32), opcode; reflexivity]
  | lazymatch goal with
    | |- (?a && ?b)%bool = false =>
        apply Bool.andb_false_iff;
        first [right; scalar_i2f_false_test opcode | left; scalar_i2f_false_test opcode]
    | |- (?a || ?b)%bool = false =>
        apply Bool.orb_false_iff; split; scalar_i2f_false_test opcode
    | |- @eq_vec ?width (@subrange_vec_dec 32 ?w ?high ?low) ?lit = false =>
        apply eq_vec_false_iff;
        let off := eval compute in (Z.to_N low) in
        let width' := eval compute in (Z.to_N (high - low + 1)) in
        let Hslice := fresh "Hslice" in
        assert (Hslice : @subrange_vec_dec 32 w high low = bv_extract off width' w)
          by (unfold subrange_vec_dec; rewrite autocast_refl; unfold to_word_idx;
              rewrite MachineWord.cast_idx_refl; reflexivity);
        rewrite Hslice; scalar_i2f_reject_slice w off width' lit
    | |- @eq_vec 32 ?w ?lit = false =>
        apply scalar_i2f_word_opcode_mismatch; [apply opcode|];
        let H := fresh "Hliteral" in intro H;
        apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H
    | |- Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 ?w 6 0) = false =>
        rewrite (sail_low7 32), opcode; reflexivity
    | |- ?x = false =>
        first [rewrite (sail_low7 32), opcode; reflexivity |
          progress (rewrite sail_slice_imm12, scalar_i2f_imm12); vm_compute; reflexivity]
    end ].

Lemma scalar_i2f_reject_candidate {A} (test : bool) (candidate : ST.M (option A))
    (rest : ST.M A) :
  test = false ->
  ST.Defs.bind (if test then candidate else ST.returnM None)
    (fun decoded => match decoded with Some value => ST.returnM value | None => rest end) = rest.
Proof. intros ->. reflexivity. Qed.

Ltac scalar_i2f_peel_false opcode :=
  first
  [ lazymatch goal with
    | |- ST.Defs.bind (if ?test then ?yes else ST.returnM None)
          (fun w => match w with Some v => ST.returnM v | None => ?rest end) = _ =>
        refine (eq_trans (scalar_i2f_reject_candidate test yes rest
          ltac:(scalar_i2f_false_test opcode)) _)
    end
  | lazymatch goal with
    | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
        refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
          ltac:(scalar_i2f_false_test opcode)) _);
        try (etransitivity; [apply MulEquiv_DecodeFull.step_none_left |])
    end ].

Ltac scalar_i2f_use_common_prefix :=
  lazymatch goal with
  | |- Sail.ext_decode (encode_fp_i2f ?fmt ?ifmt ?rm ?rd ?rs1) = _ =>
      rewrite (proj2_sig (scalar_fp_common_decoder_prefix
        (encode_fp_i2f fmt ifmt rm rd rs1)
        (scalar_i2f_opcode fmt ifmt rm rd rs1)))
  end;
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta
        [scalar_fp_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.

Lemma scalar_i2f_select_candidate {A B} (test : bool)
    (candidate other : ST.M A) (next : A -> ST.M B) :
  test = true ->
  ST.Defs.bind (if test then candidate else other) next = ST.Defs.bind candidate next.
Proof. intros ->. reflexivity. Qed.

Ltac scalar_i2f_match_candidate :=
  cbn [Sail.encdec_freg_backwards_matches];
  rewrite ?MulEquiv_DecodeFull.reg_decoding_matches;
  repeat first
    [ progress (rewrite sail_slice_imm12, scalar_i2f_imm12)
    | progress (rewrite sail_slice_funct3, scalar_i2f_encoded_rm)
    | progress (rewrite (sail_low7 32), scalar_i2f_opcode) ];
  cbn [fp_to_f_imm12 fp_to_f_funct7 fp_binary_fmt fp_f2i_int_fmt];
  reflexivity.

Ltac scalar_i2f_decode_prefix :=
  scalar_i2f_use_common_prefix;
  repeat (scalar_i2f_peel_false scalar_i2f_opcode);
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?candidate else ?other) ?next = _ =>
      let H := fresh "Hmatch" in
      assert (H : test = true) by
        (first [scalar_i2f_match_candidate |
          fail 1 "I2F decoder stopped at candidate guard:" test]);
      refine (eq_trans (scalar_i2f_select_candidate test candidate other next H) _);
      clear H; cbn beta iota zeta
  end.

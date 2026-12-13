(** * Generated decoder for floating-point precision conversion *)
From Stdlib Require Import Bool List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Decode Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude SailWordOps
  Bitfield MemComposition MulEquiv_DecodeFull ScalarAccessFpSignDecode ScalarAccessFpCvtToFEncoding
  ScalarAccessFpCvtToFState ScalarAccessFpCvtF2I64Decode.

Import ListNotations.
Open Scope Z_scope.

Local Lemma fp_precision_word_opcode_mismatch (word literal : word32) :
  bv_extract 0 7 word = Z_to_bv 7 0x53 ->
  bv_extract 0 7 literal <> Z_to_bv 7 0x53 ->
  @eq_vec 32 word literal = false.
Proof. intros Hopcode Hliteral. apply eq_vec_false_iff. intros ->. contradiction. Qed.

(* Decoder candidates sometimes compare a slice that includes both symbolic
   register bits and a fixed opcode/immediate field.  Project that comparison
   onto the fixed overlap before deciding it, as in the FCLASS decoder. *)
Local Ltac fp_precision_disjoint w off width lit field fieldwidth field_eq :=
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

Local Ltac fp_precision_reject_slice w off width lit :=
  first [fp_precision_disjoint w off width lit 0%N 7%N ScalarAccessFpCvtToFEncoding.encode_fp_to_f_opcode
        | fp_precision_disjoint w off width lit 20%N 12%N ScalarAccessFpCvtToFEncoding.encode_fp_to_f_imm12].

Local Ltac fp_precision_false_test opcode :=
  first
  [ solve [rewrite (sail_low7 32), opcode; reflexivity]
  | lazymatch goal with
    | |- (?a && ?b)%bool = false =>
        apply Bool.andb_false_iff;
        first [right; fp_precision_false_test opcode | left; fp_precision_false_test opcode]
    | |- (?a || ?b)%bool = false =>
        apply Bool.orb_false_iff; split; fp_precision_false_test opcode
    | |- @eq_vec ?width (@subrange_vec_dec 32 ?w ?high ?low) ?lit = false =>
        apply eq_vec_false_iff;
        let off := eval compute in (Z.to_N low) in
        let width' := eval compute in (Z.to_N (high - low + 1)) in
        let Hslice := fresh "Hslice" in
        assert (Hslice : @subrange_vec_dec 32 w high low = bv_extract off width' w)
          by (unfold subrange_vec_dec; rewrite autocast_refl; unfold to_word_idx;
              rewrite MachineWord.cast_idx_refl; reflexivity);
        rewrite Hslice;
        fp_precision_reject_slice w off width' lit
    | |- @eq_vec 32 ?w ?lit = false =>
        apply fp_precision_word_opcode_mismatch; [apply opcode|];
        let H := fresh "Hliteral" in intro H;
        apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H
    | |- Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 ?w 6 0) = false =>
        rewrite (sail_low7 32), opcode; reflexivity
    | |- ?x = false =>
        first [rewrite (sail_low7 32), opcode; reflexivity |
               progress (rewrite sail_slice_imm12, ScalarAccessFpCvtToFEncoding.encode_fp_to_f_imm12); vm_compute; reflexivity]
    end ].

Local Lemma fp_precision_reject_candidate {A} (test : bool) (candidate : ST.M (option A))
    (rest : ST.M A) :
  test = false ->
  ST.Defs.bind (if test then candidate else ST.returnM None)
    (fun decoded => match decoded with Some value => ST.returnM value | None => rest end) = rest.
Proof. intros ->. reflexivity. Qed.

Local Ltac fp_precision_peel_false opcode :=
  first
  [ lazymatch goal with
    | |- ST.Defs.bind (if ?test then ?yes else ST.returnM None)
          (fun w => match w with Some v => ST.returnM v | None => ?rest end) = _ =>
        refine (eq_trans (fp_precision_reject_candidate test yes rest
          ltac:(fp_precision_false_test opcode)) _)
    end
  | lazymatch goal with
    | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
        refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
          ltac:(fp_precision_false_test opcode)) _);
        try (etransitivity; [apply MulEquiv_DecodeFull.step_none_left |])
    end ].

Local Ltac fp_precision_use_common_prefix :=
  lazymatch goal with
  | |- Sail.ext_decode (encode_fp_to_f ?funct ?fmt ?rs2 ?rm ?rd ?rs1) = _ =>
      rewrite (proj2_sig (scalar_fp_common_decoder_prefix
        (encode_fp_to_f funct fmt rs2 rm rd rs1)
        (ScalarAccessFpCvtToFEncoding.encode_fp_to_f_opcode funct fmt rs2 rm rd rs1)))
  end;
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta
        [scalar_fp_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.

Local Lemma fp_precision_select_candidate {A B} (test : bool) (candidate other : ST.M A)
    (next : A -> ST.M B) :
  test = true ->
  ST.Defs.bind (if test then candidate else other) next = ST.Defs.bind candidate next.
Proof. intros ->. reflexivity. Qed.

Local Lemma fp_precision_rounding_code_matches rm :
  Sail.encdec_rounding_mode_backwards_matches (Sail.encdec_rounding_mode_forwards rm) = true.
Proof. destruct rm; reflexivity. Qed.

Local Lemma fp_precision_rounding_code_decode rm :
  Sail.encdec_rounding_mode_backwards (Sail.encdec_rounding_mode_forwards rm) = ST.returnM rm.
Proof. destruct rm; reflexivity. Qed.

Local Ltac fp_precision_match_candidate :=
  cbn [Sail.encdec_freg_backwards_matches];
  rewrite ?MulEquiv_DecodeFull.reg_decoding_matches;
  repeat first
    [ progress (rewrite sail_slice_imm12, ScalarAccessFpCvtToFEncoding.encode_fp_to_f_imm12)
    | progress (rewrite sail_slice_funct3, ScalarAccessFpCvtToFEncoding.encode_fp_to_f_rm)
    | progress (rewrite fp_precision_rounding_code_matches)
    | progress (rewrite (sail_low7 32), ScalarAccessFpCvtToFEncoding.encode_fp_to_f_opcode) ];
  reflexivity.

Local Ltac fp_precision_decode_prefix :=
  fp_precision_use_common_prefix;
  repeat (fp_precision_peel_false ScalarAccessFpCvtToFEncoding.encode_fp_to_f_opcode);
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?candidate else ?other) ?next = _ =>
      let H := fresh "Hmatch" in
      assert (H : test = true) by
        (first [fp_precision_match_candidate |
          fail 1 "precision-conversion decoder stopped at candidate guard:" test]);
      refine (eq_trans (fp_precision_select_candidate test candidate other next H) _);
      clear H; cbn beta iota zeta
  end.


Local Definition fp_precision_decoder_shape fmt rm rd rs1 : Prop :=
  let ins := scalar_fp_f2f_sail_instr fmt rm rd rs1 in
  let guard := scalar_fp_f2i_d_32_guard (match fmt with Fp32 => rs1 | Fp64 => rd end) in
  exists next : option ST.instruction -> ST.M ST.instruction,
    Sail.ext_decode (encode_fp_f2f fmt rm rd rs1) =
      ST.Defs.bind (ST.Defs.bind guard
        (fun enabled => ST.returnM (if enabled then Some ins else None))) next /\
    next (Some ins) = ST.returnM ins.

Local Ltac fp_precision_match_fields :=
  unfold encode_fp_f2f;
  fp_precision_decode_prefix;
  rewrite sail_slice_rs1, sail_slice_rd, sail_slice_funct3,
    ScalarAccessFpCvtToFEncoding.encode_fp_to_f_rs1,
    ScalarAccessFpCvtToFEncoding.encode_fp_to_f_rd,
    ScalarAccessFpCvtToFEncoding.encode_fp_to_f_rm, fp_precision_rounding_code_decode;
  reflexivity.

Local Lemma scalar_fp_precision_s_d_decoder_shape rm rd rs1 :
  fp_precision_decoder_shape Fp32 rm rd rs1.
Proof.
  unfold fp_precision_decoder_shape. cbn beta zeta iota.
  eexists. split; [fp_precision_match_fields|reflexivity].
Qed.

Local Lemma scalar_fp_precision_d_s_decoder_shape rm rd rs1 :
  fp_precision_decoder_shape Fp64 rm rd rs1.
Proof.
  unfold fp_precision_decoder_shape. cbn beta zeta iota.
  eexists. split; [fp_precision_match_fields|reflexivity].
Qed.

Theorem sail_decode_fp_precision_from_double_guard fallback s fmt rm rd rs1 trace :
  sail_run (with_registers fallback) (Sail.haveDoubleFPU tt) s true s trace ->
  exists decode_trace,
    sail_run (with_registers fallback)
      (Sail.ext_decode (encode_fp_f2f fmt rm rd rs1)) s
      (scalar_fp_f2f_sail_instr fmt rm rd rs1) s decode_trace.
Proof.
  intro Hdouble.
  assert (Hshape : fp_precision_decoder_shape fmt rm rd rs1).
  { destruct fmt; [apply scalar_fp_precision_s_d_decoder_shape|
                   apply scalar_fp_precision_d_s_decoder_shape]. }
  destruct Hshape as (next & Hdecode & Hsuccess).
  destruct (scalar_fp_f2i_d_32_guard_run fallback s
    (match fmt with Fp32 => rs1 | Fp64 => rd end) trace Hdouble) as (tg & Hguard).
  rewrite Hdecode. eexists. eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hguard|constructor].
  - rewrite Hsuccess. constructor.
Qed.

(** * Generated decoder prefix for FCVT.W.S *)
From Stdlib Require Import Bool List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Decode Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude SailWordOps
  Bitfield MemComposition MulEquiv_DecodeFull ScalarAccessFpSignDecode ScalarAccessFpCvtF2I
  ScalarAccessFpCvtF2IEncoding.

Import ListNotations.
Open Scope Z_scope.

Local Lemma fp_f2i_imm12_literal_mismatch rm rd rs1 (lit : bv 12) :
  lit <> fp_f2i_imm12 Fp32 FmtI32 ->
  @eq_vec 12 (@subrange_vec_dec 32 (encode_fp_f2i Fp32 FmtI32 rm rd rs1) 31 20) lit = false.
Proof.
  intro Hneq. apply eq_vec_false_iff.
  rewrite sail_slice_imm12.
  apply (fp_decoder_slice_mismatch (encode_fp_f2i Fp32 FmtI32 rm rd rs1)
    20 12 0 12 lit ltac:(lia)).
  change (bv_extract 20 12 (encode_fp_f2i Fp32 FmtI32 rm rd rs1) <>
    bv_extract 0 12 lit).
  rewrite encode_fp_f2i_imm12. rewrite extract_all.
  intro Heq. apply Hneq. symmetry. exact Heq.
Qed.

Local Lemma fp_f2i_word_opcode_mismatch (word literal : word32) :
  bv_extract 0 7 word = Z_to_bv 7 0x53 ->
  bv_extract 0 7 literal <> Z_to_bv 7 0x53 ->
  @eq_vec 32 word literal = false.
Proof. intros Hopcode Hliteral. apply eq_vec_false_iff. intros ->. contradiction. Qed.

Local Ltac fp_f2i_reject_imm12 :=
  apply fp_f2i_imm12_literal_mismatch;
  let H := fresh "Himm12" in intro H;
  apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H.

(* Decoder candidates sometimes compare a slice that includes both symbolic
   register bits and a fixed opcode/immediate field.  Project that comparison
   onto the fixed overlap before deciding it, as in the FCLASS decoder. *)
Local Ltac fp_f2i_disjoint w off width lit field fieldwidth field_eq :=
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

Local Ltac fp_f2i_reject_slice w off width lit :=
  first [fp_f2i_disjoint w off width lit 0%N 7%N encode_fp_f2i_opcode
        | fp_f2i_disjoint w off width lit 20%N 12%N encode_fp_f2i_imm12].

Local Ltac fp_f2i_false_test opcode :=
  first
  [ solve [rewrite (sail_low7 32), opcode; reflexivity]
  | lazymatch goal with
    | |- (?a && ?b)%bool = false =>
        apply Bool.andb_false_iff;
        first [right; fp_f2i_false_test opcode | left; fp_f2i_false_test opcode]
    | |- (?a || ?b)%bool = false =>
        apply Bool.orb_false_iff; split; fp_f2i_false_test opcode
    | |- @eq_vec 12 (@subrange_vec_dec 32 ?w 31 20) ?lit = false =>
        first [rewrite (sail_low7 32), opcode; reflexivity | fp_f2i_reject_imm12]
    | |- @eq_vec ?width (@subrange_vec_dec 32 ?w ?high ?low) ?lit = false =>
        apply eq_vec_false_iff;
        let off := eval compute in (Z.to_N low) in
        let width' := eval compute in (Z.to_N (high - low + 1)) in
        let Hslice := fresh "Hslice" in
        assert (Hslice : @subrange_vec_dec 32 w high low = bv_extract off width' w)
          by (unfold subrange_vec_dec; rewrite autocast_refl; unfold to_word_idx;
              rewrite MachineWord.cast_idx_refl; reflexivity);
        rewrite Hslice;
        fp_f2i_reject_slice w off width' lit
    | |- @eq_vec 32 ?w ?lit = false =>
        apply fp_f2i_word_opcode_mismatch; [apply opcode|];
        let H := fresh "Hliteral" in intro H;
        apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H
    | |- Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 ?w 6 0) = false =>
        rewrite (sail_low7 32), opcode; reflexivity
    | |- ?x = false =>
        first [rewrite (sail_low7 32), opcode; reflexivity |
               progress (rewrite sail_slice_imm12, encode_fp_f2i_imm12); vm_compute; reflexivity]
    end ].

Local Lemma fp_f2i_reject_candidate {A} (test : bool) (candidate : ST.M (option A))
    (rest : ST.M A) :
  test = false ->
  ST.Defs.bind (if test then candidate else ST.returnM None)
    (fun decoded => match decoded with Some value => ST.returnM value | None => rest end) = rest.
Proof. intros ->. reflexivity. Qed.

Local Ltac fp_f2i_peel_false opcode :=
  first
  [ lazymatch goal with
    | |- ST.Defs.bind (if ?test then ?yes else ST.returnM None)
          (fun w => match w with Some v => ST.returnM v | None => ?rest end) = _ =>
        refine (eq_trans (fp_f2i_reject_candidate test yes rest
          ltac:(fp_f2i_false_test opcode)) _)
    end
  | lazymatch goal with
    | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
        refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
          ltac:(fp_f2i_false_test opcode)) _);
        try (etransitivity; [apply MulEquiv_DecodeFull.step_none_left |])
    end ].

Local Ltac fp_f2i_use_common_prefix :=
  lazymatch goal with
  | |- Sail.ext_decode (encode_fp_f2i Fp32 FmtI32 ?rm ?rd ?rs1) = _ =>
      rewrite (proj2_sig (scalar_fp_common_decoder_prefix
        (encode_fp_f2i Fp32 FmtI32 rm rd rs1)
        (encode_fp_f2i_opcode Fp32 FmtI32 rm rd rs1)))
  end;
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta
        [scalar_fp_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.

Local Lemma fp_f2i_select_candidate {A B} (test : bool) (candidate other : ST.M A)
    (next : A -> ST.M B) :
  test = true ->
  ST.Defs.bind (if test then candidate else other) next = ST.Defs.bind candidate next.
Proof. intros ->. reflexivity. Qed.

Local Lemma fp_f2i_rounding_code_matches rm :
  Sail.encdec_rounding_mode_backwards_matches (Sail.encdec_rounding_mode_forwards rm) = true.
Proof. destruct rm; reflexivity. Qed.

Local Lemma fp_f2i_rounding_code_decode rm :
  Sail.encdec_rounding_mode_backwards (Sail.encdec_rounding_mode_forwards rm) = ST.returnM rm.
Proof. destruct rm; reflexivity. Qed.

Local Ltac fp_f2i_match_candidate :=
  cbn [Sail.encdec_freg_backwards_matches];
  rewrite MulEquiv_DecodeFull.reg_decoding_matches;
  repeat first
    [ progress (rewrite sail_slice_imm12, encode_fp_f2i_imm12)
    | progress (rewrite sail_slice_funct3, encode_fp_f2i_rm)
    | progress (rewrite fp_f2i_rounding_code_matches)
    | progress (rewrite (sail_low7 32), encode_fp_f2i_opcode) ];
  reflexivity.

Local Ltac fp_f2i_decode_prefix :=
  fp_f2i_use_common_prefix;
  repeat (fp_f2i_peel_false encode_fp_f2i_opcode);
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?candidate else ?other) ?next = _ =>
      let H := fresh "Hmatch" in
      assert (H : test = true) by
        (first [fp_f2i_match_candidate |
          fail 1 "FCVT.W.S decoder stopped at candidate guard:" test]);
      refine (eq_trans (fp_f2i_select_candidate test candidate other next H) _);
      clear H; cbn beta iota zeta
  end.

Local Definition fp_f2i_w_s_decoder_shape rm rd rs1 : Prop :=
  let ins := scalar_fp_f2i_s_sail_instr FmtI32 rd rs1 rm in
  exists next : option ST.instruction -> ST.M ST.instruction,
    Sail.ext_decode (encode_fp_f2i Fp32 FmtI32 rm rd rs1) =
      ST.Defs.bind
        (ST.Defs.bind (Sail.haveSingleFPU tt)
          (fun enabled => ST.returnM (if enabled then Some ins else None))) next /\
    next (Some ins) = ST.returnM ins.

Local Lemma scalar_fp_f2i_w_s_decoder_shape rm rd rs1 :
  fp_f2i_w_s_decoder_shape rm rd rs1.
Proof.
  unfold fp_f2i_w_s_decoder_shape. cbn beta zeta.
  eexists. split; [|shelve].
  fp_f2i_decode_prefix.
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = ST.Defs.bind ?wanted _ =>
      let H := fresh "Hbranch" in
      assert (H : body = wanted) by
        (rewrite sail_slice_rs1, sail_slice_rd, encode_fp_f2i_rs1,
          encode_fp_f2i_rd;
         rewrite MulEquiv_DecodeFull.reg_decoding_id;
         rewrite sail_slice_funct3, encode_fp_f2i_rm, fp_f2i_rounding_code_decode;
         reflexivity);
      rewrite H at 1; clear H; reflexivity
  end.
  Unshelve. all: reflexivity.
Qed.

Theorem sail_decode_fp_f2i_w_s_from_guard fallback s rm rd rs1 trace :
  sail_run (with_registers fallback) (Sail.haveSingleFPU tt) s true s trace ->
  exists decode_trace,
    sail_run (with_registers fallback)
      (Sail.ext_decode (encode_fp_f2i Fp32 FmtI32 rm rd rs1)) s
      (scalar_fp_f2i_s_sail_instr FmtI32 rd rs1 rm) s decode_trace.
Proof.
  intro Hguard.
  destruct (scalar_fp_f2i_w_s_decoder_shape rm rd rs1)
    as (next & Heq & Hsuccess).
  rewrite Heq. eexists. eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hguard|constructor].
  - rewrite Hsuccess. constructor.
Qed.

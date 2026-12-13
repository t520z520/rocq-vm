(** * Shared checked prefix for decoding floating-point to W/WU conversions *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast.
From RocqVMProofs.SailEquiv Require Import SailBridge SailWordOps Bitfield MemComposition MulEquiv_DecodeFull
  ScalarAccessFpSignDecode ScalarAccessFpCvtI2FDecode ScalarAccessFpCvtF2IEncoding.

Open Scope Z_scope.

Definition scalar_fp_f2i_word_int_fmt (unsigned : bool) : FpIntFmt :=
  if unsigned then FmtU32 else FmtI32.

(** W and WU share bits 31 through 21. Keep bit 20 symbolic while
    discarding the decoder candidates that cannot select either arm. *)
Lemma scalar_fp_f2i_word_top fmt unsigned rm rd rs1 :
  bv_extract 21 11 (encode_fp_f2i fmt (scalar_fp_f2i_word_int_fmt unsigned) rm rd rs1) =
  Z_to_bv 11 (match fmt with Fp32 => 0x600 | Fp64 => 0x610 end).
Proof.
  pose proof (MemComposition.bv_extract_extract 1 11 20 12 32
    (encode_fp_f2i fmt (scalar_fp_f2i_word_int_fmt unsigned) rm rd rs1) ltac:(lia))
    as Hextract.
  change (bv_extract 1 11
    (bv_extract 20 12 (encode_fp_f2i fmt (scalar_fp_f2i_word_int_fmt unsigned) rm rd rs1)) =
    bv_extract 21 11 (encode_fp_f2i fmt (scalar_fp_f2i_word_int_fmt unsigned) rm rd rs1)) in Hextract.
  rewrite <- Hextract, encode_fp_f2i_imm12.
  destruct fmt, unsigned; reflexivity.
Qed.

Ltac scalar_f2i_word_false_test :=
  first
  [ solve [rewrite (sail_low7 32), encode_fp_f2i_opcode; reflexivity]
  | lazymatch goal with
    | |- (?a && ?b)%bool = false =>
        apply Bool.andb_false_iff;
        first [right; scalar_f2i_word_false_test | left; scalar_f2i_word_false_test]
    | |- (?a || ?b)%bool = false =>
        apply Bool.orb_false_iff; split; scalar_f2i_word_false_test
    | |- @eq_vec ?width (@subrange_vec_dec 32 ?w ?high ?low) ?lit = false =>
        apply eq_vec_false_iff;
        let off := eval compute in (Z.to_N low) in
        let width' := eval compute in (Z.to_N (high - low + 1)) in
        let Hslice := fresh "Hslice" in
        assert (Hslice : @subrange_vec_dec 32 w high low = bv_extract off width' w)
          by (unfold subrange_vec_dec; rewrite autocast_refl; unfold to_word_idx;
              rewrite MachineWord.cast_idx_refl; reflexivity);
        rewrite Hslice;
        first [scalar_i2f_disjoint w off width' lit 0%N 7%N encode_fp_f2i_opcode
              | scalar_i2f_disjoint w off width' lit 21%N 11%N scalar_fp_f2i_word_top
              | scalar_i2f_disjoint w off width' lit 20%N 12%N encode_fp_f2i_imm12]
    end
  | scalar_i2f_false_test encode_fp_f2i_opcode ].

Ltac scalar_f2i_word_peel_false :=
  first
  [ lazymatch goal with
    | |- ST.Defs.bind (if ?test then ?yes else ST.returnM None)
          (fun w => match w with Some v => ST.returnM v | None => ?rest end) = _ =>
        refine (eq_trans (scalar_i2f_reject_candidate test yes rest
          ltac:(scalar_f2i_word_false_test)) _)
    end
  | lazymatch goal with
    | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
        refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
          ltac:(scalar_f2i_word_false_test)) _);
        try (etransitivity; [apply MulEquiv_DecodeFull.step_none_left |])
    end ].

Ltac scalar_f2i_word_use_common_prefix :=
  lazymatch goal with
  | |- Sail.ext_decode (encode_fp_f2i ?fmt ?ifmt ?rm ?rd ?rs1) = _ =>
      rewrite (proj2_sig (scalar_fp_common_decoder_prefix
        (encode_fp_f2i fmt ifmt rm rd rs1)
        (encode_fp_f2i_opcode fmt ifmt rm rd rs1)))
  end;
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta
        [scalar_fp_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.

(** Keep the checked prefix proofs opaque while exposing their residual
    programs for the next chunk of the generated opcode decoder. *)
Local Definition scalar_fp_f2i_s_word_prefix1 unsigned rm rd rs1 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_f2i Fp32 (scalar_fp_f2i_word_int_fmt unsigned) rm rd rs1) = rest}.
Proof.
  eexists.
  abstract (scalar_f2i_word_use_common_prefix;
    do 16 (try (scalar_f2i_word_peel_false)); reflexivity).
Defined.

Local Ltac scalar_fp_f2i_s_word_reduce_prefix :=
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta
        [scalar_fp_f2i_s_word_prefix1 scalar_fp_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.

Local Definition scalar_fp_f2i_s_word_prefix2 unsigned rm rd rs1 :
  {rest : ST.M ST.instruction |
    proj1_sig (scalar_fp_f2i_s_word_prefix1 unsigned rm rd rs1) = rest}.
Proof.
  eexists.
  abstract (scalar_fp_f2i_s_word_reduce_prefix;
    do 16 (try (scalar_f2i_word_peel_false)); reflexivity).
Defined.

Local Definition scalar_fp_f2i_s_word_prefix3 unsigned rm rd rs1 :
  {rest : ST.M ST.instruction |
    proj1_sig (scalar_fp_f2i_s_word_prefix2 unsigned rm rd rs1) = rest}.
Proof.
  eexists.
  abstract (
    lazymatch goal with
    | |- ?left = ?right =>
        let residual := eval lazy beta iota zeta delta
          [scalar_fp_f2i_s_word_prefix2 scalar_fp_f2i_s_word_prefix1
           scalar_fp_common_decoder_prefix proj1_sig] in left in
        change (residual = right)
    end;
    do 16 (try (scalar_f2i_word_peel_false)); reflexivity).
Defined.

Local Definition scalar_fp_f2i_s_word_prefix4 unsigned rm rd rs1 :
  {rest : ST.M ST.instruction |
    proj1_sig (scalar_fp_f2i_s_word_prefix3 unsigned rm rd rs1) = rest}.
Proof.
  eexists.
  abstract (
    lazymatch goal with
    | |- ?left = ?right =>
        let residual := eval lazy beta iota zeta delta
          [scalar_fp_f2i_s_word_prefix3 scalar_fp_f2i_s_word_prefix2 scalar_fp_f2i_s_word_prefix1
           scalar_fp_common_decoder_prefix proj1_sig] in left in
        change (residual = right)
    end;
    do 16 (try (scalar_f2i_word_peel_false)); reflexivity).
Defined.

Definition scalar_fp_f2i_s_word_checked_prefix unsigned rm rd rs1 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_f2i Fp32 (scalar_fp_f2i_word_int_fmt unsigned) rm rd rs1) = rest}.
Proof.
  eexists.
  rewrite (proj2_sig (scalar_fp_f2i_s_word_prefix1 unsigned rm rd rs1)),
    (proj2_sig (scalar_fp_f2i_s_word_prefix2 unsigned rm rd rs1)),
    (proj2_sig (scalar_fp_f2i_s_word_prefix3 unsigned rm rd rs1)),
    (proj2_sig (scalar_fp_f2i_s_word_prefix4 unsigned rm rd rs1)).
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta
        [scalar_fp_f2i_s_word_prefix4 scalar_fp_f2i_s_word_prefix3
         scalar_fp_f2i_s_word_prefix2 scalar_fp_f2i_s_word_prefix1
         scalar_fp_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.
  reflexivity.
Defined.

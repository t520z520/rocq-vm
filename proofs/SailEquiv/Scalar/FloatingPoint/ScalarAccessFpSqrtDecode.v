(** * Actual generated decoding of symbolic FSQRT.S and FSQRT.D words *)
From Stdlib Require Import Bool List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Decode Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  SailWordOps Bitfield MemComposition HartStateEquiv
  MachineRegisterEquiv MulEquiv_DecodeFull ScalarAccessFpBinaryState
  ScalarAccessFpSignEncoding ScalarAccessFpSignDecode ScalarAccessFpSqrtEncoding
  ScalarAccessFpSqrtState.

Open Scope Z_scope.

Local Ltac fp_sqrt_field_cases finish :=
  first
    [ finish
    | match goal with
      | H : context [fp_sqrt_funct7 ?fmt] |- _ => is_var fmt; destruct fmt; finish
      | H : context [fp_sqrt_imm12 ?fmt] |- _ => is_var fmt; destruct fmt; finish
      | H : context [Sail.encdec_rounding_mode_forwards ?rm] |- _ => is_var rm; destruct rm; finish
      end
    | match goal with
      | |- context [fp_sqrt_funct7 ?fmt] => is_var fmt; destruct fmt; finish
      | |- context [fp_sqrt_imm12 ?fmt] => is_var fmt; destruct fmt; finish
      | |- context [Sail.encdec_rounding_mode_forwards ?rm] => is_var rm; destruct rm; finish
      end ].

Local Ltac fp_sqrt_unsigned_contradiction H :=
  fp_sqrt_field_cases ltac:(vm_compute in H; discriminate H).

Local Ltac fp_sqrt_literal_false :=
  fp_sqrt_field_cases ltac:(reflexivity).

(** A rejected candidate can constrain a slice that also contains a symbolic
    register number. Project onto its overlap with one of the fixed fields. *)
Local Ltac fp_sqrt_disjoint w off width lit field fieldwidth field_eq :=
  let lo := eval compute in (N.max off field) in
  let hi := eval compute in (N.min (off + width)%N (field + fieldwidth)%N) in
  let len := eval compute in (hi - lo)%N in
  lazymatch len with N0 => fail 0 | _ => idtac end;
  let shift := eval compute in (lo - off)%N in
  let fld_shift := eval compute in (lo - field)%N in
  apply (fp_decoder_slice_mismatch w off width shift len lit ltac:(lia));
  let H := fresh "Hcandidate" in
  intro H;
  change (bv_extract lo len w = bv_extract shift len lit) in H;
  let Hfield := fresh "Hfield" in
  pose proof (MemComposition.bv_extract_extract fld_shift len field fieldwidth 32 w
    ltac:(lia)) as Hfield;
  change (bv_extract fld_shift len (bv_extract field fieldwidth w) =
    bv_extract lo len w) in Hfield;
  rewrite <- Hfield, field_eq in H;
  apply (f_equal bv_unsigned) in H;
  fp_sqrt_unsigned_contradiction H.

Local Ltac fp_sqrt_reject_slice opcode w off width lit :=
  first
    [ fp_sqrt_disjoint w off width lit 0%N 7%N opcode
    | fp_sqrt_disjoint w off width lit 12%N 3%N encode_fp_sqrt_funct3
    | fp_sqrt_disjoint w off width lit 20%N 12%N encode_fp_sqrt_imm12 ].

Local Lemma fp_sqrt_word_opcode_mismatch (word literal : word32) :
  bv_extract 0 7 word = Z_to_bv 7 0x53 ->
  bv_extract 0 7 literal <> Z_to_bv 7 0x53 ->
  @eq_vec 32 word literal = false.
Proof.
  intros Hopcode Hliteral. apply eq_vec_false_iff.
  intros ->. contradiction.
Qed.

Local Lemma fp_sqrt_imm12_funct7_mismatch fmt rm rd rs1 (literal : bv 12) :
  bv_extract 5 7 literal <> fp_sqrt_funct7 fmt ->
  @eq_vec 12 (@subrange_vec_dec 32 (encode_fp_sqrt fmt rm rd rs1) 31 20) literal = false.
Proof.
  intro Hdiff. apply eq_vec_false_iff. rewrite sail_slice_imm12.
  apply (fp_decoder_slice_mismatch (encode_fp_sqrt fmt rm rd rs1) 20 12 5 7
    literal ltac:(lia)).
  change (bv_extract 25 7 (encode_fp_sqrt fmt rm rd rs1) <> bv_extract 5 7 literal).
  rewrite encode_fp_sqrt_funct7. congruence.
Qed.

Local Ltac fp_sqrt_reject_imm12 :=
  apply fp_sqrt_imm12_funct7_mismatch;
  let H := fresh "Hliteral" in
  intro H; apply (f_equal bv_unsigned) in H; fp_sqrt_unsigned_contradiction H.

Local Ltac fp_sqrt_false_test opcode :=
  first
  [ solve [rewrite (sail_low7 32), opcode;
      first [reflexivity | rewrite Bool.andb_false_r; reflexivity]]
  | lazymatch goal with
  | |- (?a && ?b)%bool = false =>
      apply Bool.andb_false_iff;
      first [right; fp_sqrt_false_test opcode | left; fp_sqrt_false_test opcode]
  | |- (?a || ?b)%bool = false =>
      apply Bool.orb_false_iff; split; fp_sqrt_false_test opcode
  | |- @eq_vec ?width (@subrange_vec_dec 32 ?w ?high ?low) ?lit = false =>
      first [rewrite (sail_low7 32), opcode; reflexivity |
             fp_sqrt_reject_imm12 |
             rewrite sail_slice_funct7, encode_fp_sqrt_funct7; fp_sqrt_literal_false |
             rewrite sail_slice_funct3, encode_fp_sqrt_funct3; fp_sqrt_literal_false |
        apply eq_vec_false_iff;
        let off := eval compute in (Z.to_N low) in
        let n := eval compute in (Z.to_N (high - low + 1)) in
        let Hslice := fresh "Hslice" in
        assert (Hslice : @subrange_vec_dec 32 w high low = bv_extract off n w)
          by (unfold subrange_vec_dec; rewrite autocast_refl; unfold to_word_idx;
              rewrite MachineWord.cast_idx_refl; reflexivity);
        rewrite Hslice;
        fp_sqrt_reject_slice opcode w off n lit]
  | |- @eq_vec 32 ?w ?lit = false =>
      apply fp_sqrt_word_opcode_mismatch; [apply opcode|];
      let H := fresh "Hliteral" in
      intro H; apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H
  | |- Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 ?w 6 0) = false =>
      rewrite (sail_low7 32), opcode; reflexivity
  | |- ?x = false =>
      first [rewrite (sail_low7 32), opcode; reflexivity |
             fp_sqrt_reject_imm12 | reflexivity]
  end ].

Local Opaque encode_fp_sqrt.

Local Lemma fp_sqrt_reject_candidate {A} (test : bool) (candidate : ST.M (option A))
    (rest : ST.M A) :
  test = false ->
  ST.Defs.bind (if test then candidate else ST.returnM None)
    (fun decoded => match decoded with Some value => ST.returnM value | None => rest end) = rest.
Proof. intros ->. reflexivity. Qed.

Local Ltac fp_sqrt_peel_false opcode :=
  first
    [ lazymatch goal with
      | |- ST.Defs.bind (if ?test then ?yes else ST.returnM None)
            (fun w => match w with Some v => ST.returnM v | None => ?rest end) = _ =>
          refine (eq_trans (fp_sqrt_reject_candidate test yes rest ltac:(fp_sqrt_false_test opcode)) _)
      end
    | lazymatch goal with
      | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
          refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
            ltac:(fp_sqrt_false_test opcode)) _);
          try (etransitivity; [apply MulEquiv_DecodeFull.step_none_left |])
      end ].

Local Ltac fp_sqrt_use_common_prefix :=
  lazymatch goal with
  | |- Sail.ext_decode (encode_fp_sqrt ?fmt ?rm ?rd ?rs1) = _ =>
      rewrite (proj2_sig (scalar_fp_common_decoder_prefix (encode_fp_sqrt fmt rm rd rs1)
        (encode_fp_sqrt_opcode fmt rm rd rs1)))
  end;
  lazymatch goal with
  | |- ?left = ?right =>
      let residual :=
        eval lazy beta iota zeta delta [scalar_fp_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.

(** The fixed high twelve bits reject preceding OP-FP alternatives even with
    symbolic floating-point register fields. *)
Local Definition fp_sqrt_single_decoder_prefix rm rd rs1 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_sqrt Fp32 rm rd rs1) = rest}.
Proof.
  eexists.
  abstract (fp_sqrt_use_common_prefix; repeat (fp_sqrt_peel_false encode_fp_sqrt_opcode);
    reflexivity).
Defined.

Local Definition fp_sqrt_double_decoder_prefix rm rd rs1 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_sqrt Fp64 rm rd rs1) = rest}.
Proof.
  eexists.
  abstract (fp_sqrt_use_common_prefix; repeat (fp_sqrt_peel_false encode_fp_sqrt_opcode);
    reflexivity).
Defined.

Local Definition fp_sqrt_format_decoder_prefix fmt rm rd rs1 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_sqrt fmt rm rd rs1) = rest} :=
  match fmt as selected return
    {rest : ST.M ST.instruction | Sail.ext_decode (encode_fp_sqrt selected rm rd rs1) = rest}
  with
  | Fp32 => fp_sqrt_single_decoder_prefix rm rd rs1
  | Fp64 => fp_sqrt_double_decoder_prefix rm rd rs1
  end.

Local Lemma fp_sqrt_select_candidate {A B} (test : bool) (candidate other : ST.M A)
    (next : A -> ST.M B) :
  test = true ->
  ST.Defs.bind (if test then candidate else other) next = ST.Defs.bind candidate next.
Proof. intros ->. reflexivity. Qed.

Local Ltac fp_sqrt_match_candidate :=
  cbn [Sail.encdec_freg_backwards_matches];
  repeat first
    [ progress (rewrite sail_slice_imm12, encode_fp_sqrt_imm12)
    | progress (rewrite sail_slice_funct3, encode_fp_sqrt_funct3)
    | progress (rewrite fp_sqrt_rounding_code_matches)
    | progress (rewrite (sail_low7 32), encode_fp_sqrt_opcode) ];
  reflexivity.

Local Ltac fp_sqrt_decode_prefix :=
  rewrite (proj2_sig (fp_sqrt_format_decoder_prefix _ _ _ _));
  lazymatch goal with
  | |- ?left = ?right =>
      let residual :=
        eval lazy beta iota zeta delta
          [fp_sqrt_format_decoder_prefix fp_sqrt_single_decoder_prefix
             fp_sqrt_double_decoder_prefix scalar_fp_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end;
  repeat (fp_sqrt_peel_false encode_fp_sqrt_opcode);
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?candidate else ?other) ?next = _ =>
      let H := fresh "Hmatch" in
      assert (H : test = true) by
        (first [fp_sqrt_match_candidate | fail 1 "FSQRT decoder stopped at candidate guard:" test]);
      refine (eq_trans (fp_sqrt_select_candidate test candidate other next H) _);
      clear H; cbn beta iota zeta
  end.

(** The generated decoder takes the actual FPU-enable branch. The remaining
    alternatives are irrelevant once that branch returns a decoded word. *)
Local Definition scalar_fp_sqrt_shape fmt rm rd rs1 : Prop :=
  let ins := scalar_fp_sqrt_sail_instr fmt rm rd rs1 in
  exists next : option ST.instruction -> ST.M ST.instruction,
    Sail.ext_decode (encode_fp_sqrt fmt rm rd rs1) =
      ST.Defs.bind
        (ST.Defs.bind (scalar_fp_sign_guard fmt)
          (fun enabled => ST.returnM (if enabled then Some ins else None))) next /\
    next (Some ins) = ST.returnM ins.

Local Ltac prove_scalar_fp_sqrt_shape :=
  unfold scalar_fp_sqrt_shape; cbn beta zeta;
  (eexists; split; [|shelve]);
  fp_sqrt_decode_prefix;
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = ST.Defs.bind ?wanted _ =>
      let H := fresh "Hbranch" in
      assert (H : body = wanted) by
        (rewrite sail_slice_rs1, sail_slice_rd, encode_fp_sqrt_rs1, encode_fp_sqrt_rd;
         rewrite sail_slice_funct3, encode_fp_sqrt_funct3, fp_sqrt_rounding_code_decode;
         reflexivity);
      rewrite H at 1; clear H; reflexivity
  end.

Local Lemma scalar_fp_sqrt_decoder_shape fmt rm rd rs1 :
  scalar_fp_sqrt_shape fmt rm rd rs1.
Proof.
  destruct fmt.
  - prove_scalar_fp_sqrt_shape.
  - prove_scalar_fp_sqrt_shape.
  Unshelve. all: reflexivity.
Qed.

Theorem sail_decode_fp_sqrt_from_guard fallback s fmt rm rd rs1 trace :
  sail_run (with_registers fallback) (scalar_fp_sign_guard fmt) s true s trace ->
  exists decode_trace,
    sail_run (with_registers fallback)
      (Sail.ext_decode (encode_fp_sqrt fmt rm rd rs1)) s
      (scalar_fp_sqrt_sail_instr fmt rm rd rs1) s decode_trace.
Proof.
  intros Hguard.
  destruct (scalar_fp_sqrt_decoder_shape fmt rm rd rs1)
    as (next & Heq & Hsuccess).
  rewrite Heq. eexists. eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hguard | constructor].
  - rewrite Hsuccess. constructor.
Qed.

Theorem sail_decode_fp_sqrt_agrees fallback h s fmt rm rd rs1 :
  R_hart h s ->
  fp_enabled (hart_csr h) = true ->
  @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true ->
  (fmt = Fp64 ->
    @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true) ->
  exists trace, sail_run (with_registers fallback)
    (Sail.ext_decode (encode_fp_sqrt fmt rm rd rs1)) s
    (scalar_fp_sqrt_sail_instr fmt rm rd rs1) s trace.
Proof.
  intros Hhart Hfs HF HD.
  destruct (scalar_fp_sign_guard_runs fallback h s fmt Hhart Hfs HF HD) as (trace & Hguard).
  eapply sail_decode_fp_sqrt_from_guard; eassumption.
Qed.

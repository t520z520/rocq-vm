(** * Symbolic encoding and generated decoding of RV64F/D binary arithmetic *)
From Stdlib Require Import Bool List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Decode Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  SailWordOps Bitfield MemComposition HartStateEquiv
  MachineRegisterEquiv MulEquiv_DecodeFull ScalarAccessFpBinaryState
  ScalarAccessFpSignEncoding ScalarAccessFpSignDecode.

Open Scope Z_scope.

Definition fp_binary_funct5 (op : FpArithOp) : bv 5 :=
  Z_to_bv 5 (match op with FpADD => 0 | FpSUB => 1 | FpMUL => 2 | FpDIV => 3 end).

Definition fp_binary_fmt (fmt : FpWidth) : bv 2 :=
  Z_to_bv 2 (match fmt with Fp32 => 0 | Fp64 => 1 end).

Definition fp_binary_funct7 fmt op : bv 7 :=
  bv_concat 7 (fp_binary_funct5 op) (fp_binary_fmt fmt).

Definition encode_fp_binary fmt op rm (rd rs1 rs2 : freg_id) : word32 :=
  bv_concat 32 (fp_binary_funct7 fmt op)
    (bv_concat 25 rs2 (bv_concat 20 rs1
      (bv_concat 15 (Sail.encdec_rounding_mode_forwards rm) (bv_concat 12 rd (Z_to_bv 7 0x53))))).

Local Ltac fp_binary_low n m := rewrite (extract_concat_low n m) by lia.
Local Ltac fp_binary_high n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma encode_fp_binary_opcode fmt op rm rd rs1 rs2 :
  bv_extract 0 7 (encode_fp_binary fmt op rm rd rs1 rs2) = Z_to_bv 7 0x53.
Proof.
  unfold encode_fp_binary. fp_binary_low 7%N 25%N. fp_binary_low 5%N 20%N.
  fp_binary_low 5%N 15%N. fp_binary_low 3%N 12%N. fp_binary_low 5%N 7%N. apply extract_all.
Qed.

Lemma encode_fp_binary_funct7 fmt op rm rd rs1 rs2 :
  bv_extract 25 7 (encode_fp_binary fmt op rm rd rs1 rs2) = fp_binary_funct7 fmt op.
Proof. unfold encode_fp_binary. fp_binary_high 7%N 25%N. Qed.

Lemma encode_fp_binary_funct3 fmt op rm rd rs1 rs2 :
  bv_extract 12 3 (encode_fp_binary fmt op rm rd rs1 rs2) = Sail.encdec_rounding_mode_forwards rm.
Proof.
  unfold encode_fp_binary. fp_binary_low 7%N 25%N.
  fp_binary_low 5%N 20%N. fp_binary_low 5%N 15%N. fp_binary_high 3%N 12%N.
Qed.

Lemma encode_fp_binary_rs1 fmt op rm rd rs1 rs2 :
  bv_extract 15 5 (encode_fp_binary fmt op rm rd rs1 rs2) = rs1.
Proof.
  unfold encode_fp_binary. fp_binary_low 7%N 25%N. fp_binary_low 5%N 20%N. fp_binary_high 5%N 15%N.
Qed.

Lemma encode_fp_binary_rs2 fmt op rm rd rs1 rs2 :
  bv_extract 20 5 (encode_fp_binary fmt op rm rd rs1 rs2) = rs2.
Proof. unfold encode_fp_binary. fp_binary_low 7%N 25%N. fp_binary_high 5%N 20%N. Qed.

Lemma encode_fp_binary_rd fmt op rm rd rs1 rs2 :
  bv_extract 7 5 (encode_fp_binary fmt op rm rd rs1 rs2) = rd.
Proof.
  unfold encode_fp_binary. fp_binary_low 7%N 25%N.
  fp_binary_low 5%N 20%N. fp_binary_low 5%N 15%N. fp_binary_low 3%N 12%N. fp_binary_high 5%N 7%N.
Qed.

Local Lemma encode_fp_binary_funct5 fmt op rm rd rs1 rs2 :
  bv_extract 27 5 (encode_fp_binary fmt op rm rd rs1 rs2) = fp_binary_funct5 op.
Proof.
  pose proof (MemComposition.bv_extract_extract 2 5 25 7 32
    (encode_fp_binary fmt op rm rd rs1 rs2) ltac:(lia)) as H.
  change (bv_extract 2 5 (bv_extract 25 7 (encode_fp_binary fmt op rm rd rs1 rs2)) =
    bv_extract 27 5 (encode_fp_binary fmt op rm rd rs1 rs2)) in H.
  rewrite <- H, encode_fp_binary_funct7.
  unfold fp_binary_funct7. fp_binary_high 5%N 2%N.
Qed.

Local Lemma encode_fp_binary_fmt fmt op rm rd rs1 rs2 :
  bv_extract 25 2 (encode_fp_binary fmt op rm rd rs1 rs2) = fp_binary_fmt fmt.
Proof.
  pose proof (MemComposition.bv_extract_extract 0 2 25 7 32
    (encode_fp_binary fmt op rm rd rs1 rs2) ltac:(lia)) as H.
  change (bv_extract 0 2 (bv_extract 25 7 (encode_fp_binary fmt op rm rd rs1 rs2)) =
    bv_extract 25 2 (encode_fp_binary fmt op rm rd rs1 rs2)) in H.
  rewrite <- H, encode_fp_binary_funct7.
  unfold fp_binary_funct7. fp_binary_low 5%N 2%N. apply extract_all.
Qed.

Lemma vm_decode_fp_binary fmt op rm rd rs1 rs2 :
  decode32 (encode_fp_binary fmt op rm rd rs1 rs2) =
  Some (I_FArith fmt op (Sail.encdec_rounding_mode_forwards rm) rd rs1 rs2).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_fp_binary_opcode.
  change (bv_unsigned (Z_to_bv 7 0x53)) with 0x53.
  cbn beta iota zeta.
  rewrite encode_fp_binary_fmt, encode_fp_binary_funct5, encode_fp_binary_funct3,
    encode_fp_binary_rd, encode_fp_binary_rs1, encode_fp_binary_rs2.
  destruct fmt, op; reflexivity.
Qed.

Local Lemma fp_binary_rounding_code_matches rm :
  Sail.encdec_rounding_mode_backwards_matches (Sail.encdec_rounding_mode_forwards rm) = true.
Proof. destruct rm; reflexivity. Qed.

Local Lemma fp_binary_rounding_code_decode rm :
  Sail.encdec_rounding_mode_backwards (Sail.encdec_rounding_mode_forwards rm) = ST.returnM rm.
Proof. destruct rm; reflexivity. Qed.

Local Ltac fp_binary_field_cases finish :=
  first
    [ finish
    | match goal with
      | H : context [fp_binary_funct7 ?fmt ?op] |- _ =>
          try (is_var fmt; destruct fmt); try (is_var op; destruct op); finish
      | H : context [Sail.encdec_rounding_mode_forwards ?rm] |- _ =>
          is_var rm; destruct rm; finish
      end
    | match goal with
      | |- context [fp_binary_funct7 ?fmt ?op] =>
          try (is_var fmt; destruct fmt); try (is_var op; destruct op); finish
      | |- context [Sail.encdec_rounding_mode_forwards ?rm] =>
          is_var rm; destruct rm; finish
      end ].

Local Ltac fp_binary_unsigned_contradiction H :=
  fp_binary_field_cases ltac:(vm_compute in H; discriminate H).

Local Ltac fp_binary_literal_false :=
  fp_binary_field_cases ltac:(reflexivity).

(** A rejected candidate can constrain a slice that also contains a symbolic
    register number. Project onto its overlap with one of the fixed fields. *)
Local Ltac fp_binary_disjoint w off width lit field fieldwidth field_eq :=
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
  fp_binary_unsigned_contradiction H.

Local Ltac fp_binary_reject_slice opcode w off width lit :=
  first
    [ fp_binary_disjoint w off width lit 0%N 7%N opcode
    | fp_binary_disjoint w off width lit 12%N 3%N encode_fp_binary_funct3
    | fp_binary_disjoint w off width lit 25%N 7%N encode_fp_binary_funct7 ].

Local Lemma fp_binary_word_opcode_mismatch (word literal : word32) :
  bv_extract 0 7 word = Z_to_bv 7 0x53 ->
  bv_extract 0 7 literal <> Z_to_bv 7 0x53 ->
  @eq_vec 32 word literal = false.
Proof.
  intros Hopcode Hliteral. apply eq_vec_false_iff.
  intros ->. contradiction.
Qed.

Local Lemma fp_binary_imm12_funct7_mismatch fmt op rm rd rs1 rs2 (literal : bv 12) :
  bv_extract 5 7 literal <> fp_binary_funct7 fmt op ->
  @eq_vec 12 (@subrange_vec_dec 32 (encode_fp_binary fmt op rm rd rs1 rs2) 31 20) literal = false.
Proof.
  intro Hdiff. apply eq_vec_false_iff. rewrite sail_slice_imm12.
  apply (fp_decoder_slice_mismatch (encode_fp_binary fmt op rm rd rs1 rs2) 20 12 5 7
    literal ltac:(lia)).
  change (bv_extract 25 7 (encode_fp_binary fmt op rm rd rs1 rs2) <> bv_extract 5 7 literal).
  rewrite encode_fp_binary_funct7. congruence.
Qed.

Local Ltac fp_binary_reject_imm12 :=
  apply fp_binary_imm12_funct7_mismatch;
  let H := fresh "Hliteral" in
  intro H; apply (f_equal bv_unsigned) in H; fp_binary_unsigned_contradiction H.

Local Ltac fp_binary_false_test opcode :=
  first
  [ solve [rewrite (sail_low7 32), opcode;
      first [reflexivity | rewrite Bool.andb_false_r; reflexivity]]
  | lazymatch goal with
  | |- (?a && ?b)%bool = false =>
      apply Bool.andb_false_iff;
      first [right; fp_binary_false_test opcode | left; fp_binary_false_test opcode]
  | |- (?a || ?b)%bool = false =>
      apply Bool.orb_false_iff; split; fp_binary_false_test opcode
  | |- @eq_vec ?width (@subrange_vec_dec 32 ?w ?high ?low) ?lit = false =>
      first [rewrite (sail_low7 32), opcode; reflexivity |
             fp_binary_reject_imm12 |
             rewrite sail_slice_funct7, encode_fp_binary_funct7; fp_binary_literal_false |
             rewrite sail_slice_funct3, encode_fp_binary_funct3; fp_binary_literal_false |
        apply eq_vec_false_iff;
        let off := eval compute in (Z.to_N low) in
        let n := eval compute in (Z.to_N (high - low + 1)) in
        let Hslice := fresh "Hslice" in
        assert (Hslice : @subrange_vec_dec 32 w high low = bv_extract off n w)
          by (unfold subrange_vec_dec; rewrite autocast_refl; unfold to_word_idx;
              rewrite MachineWord.cast_idx_refl; reflexivity);
        rewrite Hslice;
        fp_binary_reject_slice opcode w off n lit]
  | |- @eq_vec 32 ?w ?lit = false =>
      apply fp_binary_word_opcode_mismatch; [apply opcode|];
      let H := fresh "Hliteral" in
      intro H; apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H
  | |- Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 ?w 6 0) = false =>
      rewrite (sail_low7 32), opcode; reflexivity
  | |- ?x = false =>
      first [rewrite (sail_low7 32), opcode; reflexivity |
             fp_binary_reject_imm12 | reflexivity]
  end ].

Local Opaque encode_fp_binary.

Local Lemma fp_binary_reject_candidate {A} (test : bool) (candidate : ST.M (option A))
    (rest : ST.M A) :
  test = false ->
  ST.Defs.bind (if test then candidate else ST.returnM None)
    (fun decoded => match decoded with Some value => ST.returnM value | None => rest end) = rest.
Proof. intros ->. reflexivity. Qed.

Local Ltac fp_binary_peel_false opcode :=
  first
    [ lazymatch goal with
      | |- ST.Defs.bind (if ?test then ?yes else ST.returnM None)
            (fun w => match w with Some v => ST.returnM v | None => ?rest end) = _ =>
          refine (eq_trans (fp_binary_reject_candidate test yes rest ltac:(fp_binary_false_test opcode)) _)
      end
    | lazymatch goal with
      | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
          refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
            ltac:(fp_binary_false_test opcode)) _);
          try (etransitivity; [apply MulEquiv_DecodeFull.step_none_left |])
      end ].

Local Ltac fp_binary_use_common_prefix :=
  lazymatch goal with
  | |- Sail.ext_decode (encode_fp_binary ?fmt ?op ?rm ?rd ?rs1 ?rs2) = _ =>
      rewrite (proj2_sig (scalar_fp_common_decoder_prefix (encode_fp_binary fmt op rm rd rs1 rs2)
        (encode_fp_binary_opcode fmt op rm rd rs1 rs2)))
  end;
  lazymatch goal with
  | |- ?left = ?right =>
      let residual :=
        eval lazy beta iota zeta delta [scalar_fp_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.

(** The fixed format eliminates another shared sequence before the
    operation field selects one of the four binary variants. *)
Local Definition fp_binary_single_decoder_prefix op rm rd rs1 rs2 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_binary Fp32 op rm rd rs1 rs2) = rest}.
Proof.
  eexists.
  abstract (fp_binary_use_common_prefix; repeat (fp_binary_peel_false encode_fp_binary_opcode);
    reflexivity).
Defined.

Local Definition fp_binary_double_decoder_prefix op rm rd rs1 rs2 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_binary Fp64 op rm rd rs1 rs2) = rest}.
Proof.
  eexists.
  abstract (fp_binary_use_common_prefix; repeat (fp_binary_peel_false encode_fp_binary_opcode);
    reflexivity).
Defined.

Local Definition fp_binary_format_decoder_prefix fmt op rm rd rs1 rs2 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_binary fmt op rm rd rs1 rs2) = rest} :=
  match fmt as selected return
    {rest : ST.M ST.instruction | Sail.ext_decode (encode_fp_binary selected op rm rd rs1 rs2) = rest}
  with
  | Fp32 => fp_binary_single_decoder_prefix op rm rd rs1 rs2
  | Fp64 => fp_binary_double_decoder_prefix op rm rd rs1 rs2
  end.

Local Lemma fp_binary_select_candidate {A B} (test : bool) (candidate other : ST.M A)
    (next : A -> ST.M B) :
  test = true ->
  ST.Defs.bind (if test then candidate else other) next = ST.Defs.bind candidate next.
Proof. intros ->. reflexivity. Qed.

Local Ltac fp_binary_match_candidate :=
  cbn [Sail.encdec_freg_backwards_matches];
  repeat first
    [ progress (rewrite sail_slice_funct7, encode_fp_binary_funct7)
    | progress (rewrite sail_slice_funct3, encode_fp_binary_funct3)
    | progress (rewrite fp_binary_rounding_code_matches)
    | progress (rewrite (sail_low7 32), encode_fp_binary_opcode) ];
  reflexivity.

Local Ltac fp_binary_decode_prefix :=
  rewrite (proj2_sig (fp_binary_format_decoder_prefix _ _ _ _ _ _));
  lazymatch goal with
  | |- ?left = ?right =>
      let residual :=
        eval lazy beta iota zeta delta
          [fp_binary_format_decoder_prefix fp_binary_single_decoder_prefix
             fp_binary_double_decoder_prefix scalar_fp_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end;
  repeat (fp_binary_peel_false encode_fp_binary_opcode);
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?candidate else ?other) ?next = _ =>
      let H := fresh "Hmatch" in
      assert (H : test = true) by
        (first [fp_binary_match_candidate | fail 1 "FP binary decoder stopped at candidate guard:" test]);
      refine (eq_trans (fp_binary_select_candidate test candidate other next H) _);
      clear H; cbn beta iota zeta
  end.

(** The generated decoder takes the actual FPU-enable branch. The remaining
    alternatives are irrelevant once that branch returns a decoded word. *)
Local Definition scalar_fp_binary_shape fmt op rm rd rs1 rs2 : Prop :=
  let ins := scalar_fp_binary_sail_instr fmt op rm rd rs1 rs2 in
  exists next : option ST.instruction -> ST.M ST.instruction,
    Sail.ext_decode (encode_fp_binary fmt op rm rd rs1 rs2) =
      ST.Defs.bind
        (ST.Defs.bind (scalar_fp_sign_guard fmt)
          (fun enabled => ST.returnM (if enabled then Some ins else None))) next /\
    next (Some ins) = ST.returnM ins.

Local Ltac prove_scalar_fp_binary_shape :=
  unfold scalar_fp_binary_shape; cbn beta zeta;
  (eexists; split; [|shelve]);
  fp_binary_decode_prefix;
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = ST.Defs.bind ?wanted _ =>
      let H := fresh "Hbranch" in
      assert (H : body = wanted) by
        (rewrite sail_slice_rs2, sail_slice_rs1, sail_slice_rd,
           encode_fp_binary_rs2, encode_fp_binary_rs1, encode_fp_binary_rd;
         rewrite sail_slice_funct3, encode_fp_binary_funct3, fp_binary_rounding_code_decode;
         reflexivity);
      rewrite H at 1; clear H; reflexivity
  end.

Local Lemma scalar_fp_binary_decoder_shape_S op rm rd rs1 rs2 :
  scalar_fp_binary_shape Fp32 op rm rd rs1 rs2.
Proof.
  destruct op.
  - prove_scalar_fp_binary_shape.
  - prove_scalar_fp_binary_shape.
  - prove_scalar_fp_binary_shape.
  - prove_scalar_fp_binary_shape.
  Unshelve. all: reflexivity.
Qed.

Local Lemma scalar_fp_binary_decoder_shape_D op rm rd rs1 rs2 :
  scalar_fp_binary_shape Fp64 op rm rd rs1 rs2.
Proof.
  destruct op.
  - prove_scalar_fp_binary_shape.
  - prove_scalar_fp_binary_shape.
  - prove_scalar_fp_binary_shape.
  - prove_scalar_fp_binary_shape.
  Unshelve. all: reflexivity.
Qed.

Local Lemma scalar_fp_binary_decoder_shape fmt op rm rd rs1 rs2 :
  scalar_fp_binary_shape fmt op rm rd rs1 rs2.
Proof.
  destruct fmt; [apply scalar_fp_binary_decoder_shape_S | apply scalar_fp_binary_decoder_shape_D].
Qed.

Theorem sail_decode_fp_binary_from_guard fallback s fmt op rm rd rs1 rs2 trace :
  sail_run (with_registers fallback) (scalar_fp_sign_guard fmt) s true s trace ->
  exists decode_trace,
    sail_run (with_registers fallback)
      (Sail.ext_decode (encode_fp_binary fmt op rm rd rs1 rs2)) s
      (scalar_fp_binary_sail_instr fmt op rm rd rs1 rs2) s decode_trace.
Proof.
  intros Hguard.
  destruct (scalar_fp_binary_decoder_shape fmt op rm rd rs1 rs2)
    as (next & Heq & Hsuccess).
  rewrite Heq. eexists. eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hguard | constructor].
  - rewrite Hsuccess. constructor.
Qed.

Theorem sail_decode_fp_binary_agrees fallback h s fmt op rm rd rs1 rs2 :
  R_hart h s ->
  fp_enabled (hart_csr h) = true ->
  @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true ->
  (fmt = Fp64 ->
    @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true) ->
  exists trace, sail_run (with_registers fallback)
    (Sail.ext_decode (encode_fp_binary fmt op rm rd rs1 rs2)) s
    (scalar_fp_binary_sail_instr fmt op rm rd rs1 rs2) s trace.
Proof.
  intros Hhart Hfs HF HD.
  destruct (scalar_fp_sign_guard_runs fallback h s fmt Hhart Hfs HF HD) as (trace & Hguard).
  eapply sail_decode_fp_binary_from_guard; eassumption.
Qed.

(** * Actual generated decoding of symbolic RV64F/D fused multiply-add words *)
From Stdlib Require Import Bool List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Decode Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  SailWordOps Bitfield MemComposition HartStateEquiv
  MachineRegisterEquiv MulEquiv_DecodeFull ScalarAccessFpFmaState ScalarAccessFpFmaEncoding
  ScalarAccessFpSignEncoding ScalarAccessFpSignDecode.

Open Scope Z_scope.

Local Lemma fp_fma_rounding_code_matches rm :
  Sail.encdec_rounding_mode_backwards_matches (Sail.encdec_rounding_mode_forwards rm) = true.
Proof. destruct rm; reflexivity. Qed.

Local Lemma fp_fma_rounding_code_decode rm :
  Sail.encdec_rounding_mode_backwards (Sail.encdec_rounding_mode_forwards rm) = ST.returnM rm.
Proof. destruct rm; reflexivity. Qed.

Local Ltac fp_fma_field_cases finish :=
  first
    [ finish
    | match goal with
      | H : context [fp_fma_opcode ?op] |- _ => is_var op; destruct op; finish
      | H : context [fp_fma_fmt ?fmt] |- _ => is_var fmt; destruct fmt; finish
      | H : context [Sail.encdec_rounding_mode_forwards ?rm] |- _ => is_var rm; destruct rm; finish
      end
    | match goal with
      | |- context [fp_fma_opcode ?op] => is_var op; destruct op; finish
      | |- context [fp_fma_fmt ?fmt] => is_var fmt; destruct fmt; finish
      | |- context [Sail.encdec_rounding_mode_forwards ?rm] => is_var rm; destruct rm; finish
      end ].

Local Ltac fp_fma_unsigned_contradiction H :=
  fp_fma_field_cases ltac:(vm_compute in H; discriminate H).

Local Ltac fp_fma_literal_false :=
  fp_fma_field_cases ltac:(reflexivity).

(** A rejected candidate can constrain a slice that also contains a symbolic
    register number. Project onto its overlap with one of the fixed fields. *)
Local Ltac fp_fma_disjoint w off width lit field fieldwidth field_eq :=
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
  fp_fma_unsigned_contradiction H.

Local Ltac fp_fma_reject_slice opcode w off width lit :=
  first
    [ fp_fma_disjoint w off width lit 0%N 7%N opcode
    | fp_fma_disjoint w off width lit 12%N 3%N encode_fp_fma_funct3
    | fp_fma_disjoint w off width lit 25%N 2%N encode_fp_fma_fmt ].

Local Lemma sail_slice_fma_fmt (w : word32) :
  @subrange_vec_dec 32 w 26 25 = bv_extract 25 2 w.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl. unfold to_word_idx.
  rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Local Lemma sail_slice_fma_rs3 (w : word32) :
  @subrange_vec_dec 32 w 31 27 = bv_extract 27 5 w.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl. unfold to_word_idx.
  rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Local Lemma fp_fma_word_opcode_mismatch (word literal : word32) (op : FpFmaOp) :
  bv_extract 0 7 word = fp_fma_opcode op ->
  bv_extract 0 7 literal <> fp_fma_opcode op ->
  @eq_vec 32 word literal = false.
Proof.
  intros Hopcode Hliteral. apply eq_vec_false_iff.
  intros ->. contradiction.
Qed.

Local Ltac fp_fma_false_test opcode :=
  first
  [ solve [rewrite (sail_low7 32), opcode;
      first [fp_fma_literal_false | rewrite Bool.andb_false_r; fp_fma_literal_false]]
  | lazymatch goal with
  | |- (?a && ?b)%bool = false =>
      apply Bool.andb_false_iff;
      first [right; fp_fma_false_test opcode | left; fp_fma_false_test opcode]
  | |- (?a || ?b)%bool = false =>
      apply Bool.orb_false_iff; split; fp_fma_false_test opcode
  | |- @eq_vec ?width (@subrange_vec_dec 32 ?w ?high ?low) ?lit = false =>
      first [rewrite (sail_low7 32), opcode; fp_fma_literal_false |
             rewrite sail_slice_fma_fmt, encode_fp_fma_fmt; fp_fma_literal_false |
             rewrite sail_slice_funct3, encode_fp_fma_funct3; fp_fma_literal_false |
        apply eq_vec_false_iff;
        let off := eval compute in (Z.to_N low) in
        let n := eval compute in (Z.to_N (high - low + 1)) in
        let Hslice := fresh "Hslice" in
        assert (Hslice : @subrange_vec_dec 32 w high low = bv_extract off n w)
          by (unfold subrange_vec_dec; rewrite autocast_refl; unfold to_word_idx;
              rewrite MachineWord.cast_idx_refl; reflexivity);
        rewrite Hslice;
        fp_fma_reject_slice opcode w off n lit]
  | |- @eq_vec 32 ?w ?lit = false =>
      eapply fp_fma_word_opcode_mismatch; [apply opcode|];
      let H := fresh "Hliteral" in
      intro H; apply (f_equal bv_unsigned) in H; fp_fma_unsigned_contradiction H
  | |- Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 ?w 6 0) = false =>
      rewrite (sail_low7 32), opcode; fp_fma_literal_false
  | |- ?x = false =>
      first [rewrite (sail_low7 32), opcode; fp_fma_literal_false |
             reflexivity]
  end ].

Local Opaque encode_fp_fma.

Local Lemma fp_fma_reject_candidate {A} (test : bool) (candidate : ST.M (option A))
    (rest : ST.M A) :
  test = false ->
  ST.Defs.bind (if test then candidate else ST.returnM None)
    (fun decoded => match decoded with Some value => ST.returnM value | None => rest end) = rest.
Proof. intros ->. reflexivity. Qed.

Local Ltac fp_fma_peel_false opcode :=
  first
    [ lazymatch goal with
      | |- ST.Defs.bind (if ?test then ?yes else ST.returnM None)
            (fun w => match w with Some v => ST.returnM v | None => ?rest end) = _ =>
          refine (eq_trans (fp_fma_reject_candidate test yes rest ltac:(fp_fma_false_test opcode)) _)
      end
    | lazymatch goal with
      | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
          refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
            ltac:(fp_fma_false_test opcode)) _);
          try (etransitivity; [apply MulEquiv_DecodeFull.step_none_left |])
      end ].

Local Lemma fp_fma_not_zicbop fmt op rm rd rs1 rs2 rs3 :
  @eq_vec 15 (@subrange_vec_dec 32 (encode_fp_fma fmt op rm rd rs1 rs2 rs3) 14 0)
    (Z_to_bv 15 0x6013) = false.
Proof.
  apply eq_vec_false_iff. rewrite (sail_low15 32).
  intro Heq. apply (f_equal (bv_extract 0 7)) in Heq.
  rewrite MemComposition.bv_extract_extract in Heq by lia.
  change (bv_extract 0 7 (encode_fp_fma fmt op rm rd rs1 rs2 rs3) =
    bv_extract 0 7 (Z_to_bv 15 0x6013)) in Heq.
  rewrite encode_fp_fma_opcode in Heq.
  apply (f_equal bv_unsigned) in Heq. destruct op; vm_compute in Heq; discriminate Heq.
Qed.

Local Ltac fp_fma_skip_pause_lp :=
  lazymatch goal with
  | |- ST.Defs.bind
        (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Zihintpause) (ST.returnM ?bp))
        (fun w => ST.Defs.bind
           (if w then _ else
              ST.Defs.bind
                (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Zicfilp) (ST.returnM ?bl))
                (fun w' => if w' then _ else _))
           ?K) = _ =>
      refine (eq_trans (MulEquiv_DecodeFull.skip_pause_lp bp bl _ _ _ K) _)
  end.

Local Ltac fp_fma_start_decoder :=
  unfold Sail.ext_decode, Sail.encdec_backwards; cbn beta zeta;
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
      refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
        ltac:(apply Bool.andb_false_iff; right; apply fp_fma_not_zicbop)) _);
      etransitivity; [apply MulEquiv_DecodeFull.step_none_left |]
  end;
  rewrite MulEquiv_DecodeFull.skip_disabled_ntl at 1;
  etransitivity; [apply MulEquiv_DecodeFull.step_none_left |];
  fp_fma_skip_pause_lp.

Local Definition fp_fma_common_decoder_prefix fmt op rm rd rs1 rs2 rs3 :
  {rest : ST.M ST.instruction | Sail.ext_decode (encode_fp_fma fmt op rm rd rs1 rs2 rs3) = rest}.
Proof.
  eexists.
  abstract (fp_fma_start_decoder; repeat (fp_fma_peel_false encode_fp_fma_opcode); reflexivity).
Defined.

Local Ltac fp_fma_use_common_prefix :=
  rewrite (proj2_sig (fp_fma_common_decoder_prefix _ _ _ _ _ _ _));
  lazymatch goal with
  | |- ?left = ?right =>
      let residual :=
        eval lazy beta iota zeta delta [fp_fma_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.

(** The fixed format eliminates another shared sequence before the
    operation field selects one of the four binary variants. *)
Local Definition fp_fma_single_decoder_prefix op rm rd rs1 rs2 rs3 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_fma Fp32 op rm rd rs1 rs2 rs3) = rest}.
Proof.
  eexists.
  abstract (fp_fma_use_common_prefix; repeat (fp_fma_peel_false encode_fp_fma_opcode);
    reflexivity).
Defined.

Local Definition fp_fma_double_decoder_prefix op rm rd rs1 rs2 rs3 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_fma Fp64 op rm rd rs1 rs2 rs3) = rest}.
Proof.
  eexists.
  abstract (fp_fma_use_common_prefix; repeat (fp_fma_peel_false encode_fp_fma_opcode);
    reflexivity).
Defined.

Local Definition fp_fma_format_decoder_prefix fmt op rm rd rs1 rs2 rs3 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_fma fmt op rm rd rs1 rs2 rs3) = rest} :=
  match fmt as selected return
    {rest : ST.M ST.instruction | Sail.ext_decode (encode_fp_fma selected op rm rd rs1 rs2 rs3) = rest}
  with
  | Fp32 => fp_fma_single_decoder_prefix op rm rd rs1 rs2 rs3
  | Fp64 => fp_fma_double_decoder_prefix op rm rd rs1 rs2 rs3
  end.

Local Lemma fp_fma_select_candidate {A B} (test : bool) (candidate other : ST.M A)
    (next : A -> ST.M B) :
  test = true ->
  ST.Defs.bind (if test then candidate else other) next = ST.Defs.bind candidate next.
Proof. intros ->. reflexivity. Qed.

Local Ltac fp_fma_match_candidate :=
  cbn [Sail.encdec_freg_backwards_matches];
  repeat first
    [ progress (rewrite sail_slice_fma_fmt, encode_fp_fma_fmt)
    | progress (rewrite sail_slice_funct3, encode_fp_fma_funct3)
    | progress (rewrite fp_fma_rounding_code_matches)
    | progress (rewrite (sail_low7 32), encode_fp_fma_opcode) ];
  reflexivity.

Local Ltac fp_fma_decode_prefix :=
  rewrite (proj2_sig (fp_fma_format_decoder_prefix _ _ _ _ _ _ _));
  lazymatch goal with
  | |- ?left = ?right =>
      let residual :=
        eval lazy beta iota zeta delta
          [fp_fma_format_decoder_prefix fp_fma_single_decoder_prefix
             fp_fma_double_decoder_prefix fp_fma_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end;
  repeat (fp_fma_peel_false encode_fp_fma_opcode);
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?candidate else ?other) ?next = _ =>
      let H := fresh "Hmatch" in
      assert (H : test = true) by
        (first [fp_fma_match_candidate | fail 1 "FMA decoder stopped at candidate guard:" test]);
      refine (eq_trans (fp_fma_select_candidate test candidate other next H) _);
      clear H; cbn beta iota zeta
  end.

(** The generated decoder takes the actual FPU-enable branch. The remaining
    alternatives are irrelevant once that branch returns a decoded word. *)
Local Definition scalar_fp_fma_shape fmt op rm rd rs1 rs2 rs3 : Prop :=
  let ins := scalar_fp_fma_sail_instr fmt op rm rd rs1 rs2 rs3 in
  exists next : option ST.instruction -> ST.M ST.instruction,
    Sail.ext_decode (encode_fp_fma fmt op rm rd rs1 rs2 rs3) =
      ST.Defs.bind
        (ST.Defs.bind (scalar_fp_sign_guard fmt)
          (fun enabled => ST.returnM (if enabled then Some ins else None))) next /\
    next (Some ins) = ST.returnM ins.

Local Ltac prove_scalar_fp_fma_shape :=
  unfold scalar_fp_fma_shape; cbn beta zeta;
  (eexists; split; [|shelve]);
  fp_fma_decode_prefix;
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = ST.Defs.bind ?wanted _ =>
      let H := fresh "Hbranch" in
      assert (H : body = wanted) by
        (rewrite sail_slice_fma_rs3, sail_slice_rs2, sail_slice_rs1, sail_slice_rd,
           encode_fp_fma_rs3, encode_fp_fma_rs2, encode_fp_fma_rs1, encode_fp_fma_rd;
         rewrite sail_slice_funct3, encode_fp_fma_funct3, fp_fma_rounding_code_decode;
         reflexivity);
      rewrite H at 1; clear H; reflexivity
  end.

Local Lemma scalar_fp_fma_decoder_shape_S op rm rd rs1 rs2 rs3 :
  scalar_fp_fma_shape Fp32 op rm rd rs1 rs2 rs3.
Proof.
  destruct op.
  - prove_scalar_fp_fma_shape.
  - prove_scalar_fp_fma_shape.
  - prove_scalar_fp_fma_shape.
  - prove_scalar_fp_fma_shape.
  Unshelve. all: reflexivity.
Qed.

Local Lemma scalar_fp_fma_decoder_shape_D op rm rd rs1 rs2 rs3 :
  scalar_fp_fma_shape Fp64 op rm rd rs1 rs2 rs3.
Proof.
  destruct op.
  - prove_scalar_fp_fma_shape.
  - prove_scalar_fp_fma_shape.
  - prove_scalar_fp_fma_shape.
  - prove_scalar_fp_fma_shape.
  Unshelve. all: reflexivity.
Qed.

Local Lemma scalar_fp_fma_decoder_shape fmt op rm rd rs1 rs2 rs3 :
  scalar_fp_fma_shape fmt op rm rd rs1 rs2 rs3.
Proof.
  destruct fmt; [apply scalar_fp_fma_decoder_shape_S | apply scalar_fp_fma_decoder_shape_D].
Qed.

Theorem sail_decode_fp_fma_from_guard fallback s fmt op rm rd rs1 rs2 rs3 trace :
  sail_run (with_registers fallback) (scalar_fp_sign_guard fmt) s true s trace ->
  exists decode_trace,
    sail_run (with_registers fallback)
      (Sail.ext_decode (encode_fp_fma fmt op rm rd rs1 rs2 rs3)) s
      (scalar_fp_fma_sail_instr fmt op rm rd rs1 rs2 rs3) s decode_trace.
Proof.
  intros Hguard.
  destruct (scalar_fp_fma_decoder_shape fmt op rm rd rs1 rs2 rs3)
    as (next & Heq & Hsuccess).
  rewrite Heq. eexists. eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hguard | constructor].
  - rewrite Hsuccess. constructor.
Qed.

Theorem sail_decode_fp_fma_agrees fallback h s fmt op rm rd rs1 rs2 rs3 :
  R_hart h s ->
  fp_enabled (hart_csr h) = true ->
  @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true ->
  (fmt = Fp64 ->
    @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true) ->
  exists trace, sail_run (with_registers fallback)
    (Sail.ext_decode (encode_fp_fma fmt op rm rd rs1 rs2 rs3)) s
    (scalar_fp_fma_sail_instr fmt op rm rd rs1 rs2 rs3) s trace.
Proof.
  intros Hhart Hfs HF HD.
  destruct (scalar_fp_sign_guard_runs fallback h s fmt Hhart Hfs HF HD) as (trace & Hguard).
  eapply sail_decode_fp_fma_from_guard; eassumption.
Qed.

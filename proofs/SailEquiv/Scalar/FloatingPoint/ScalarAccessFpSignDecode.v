(** * Symbolic instruction words and actual generated FSGNJ decoding *)
From Stdlib Require Import Bool List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Decode Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  SailWordOps Bitfield MemComposition MulEquiv_DecodeFull HartStateEquiv
  MachineRegisterEquiv FloatEquiv_Freg FloatEquiv_Dirty ScalarAccessFpSignState
  ScalarAccessFpSignEncoding.

Open Scope Z_scope.

(** A mismatch in any included slice rules out the wider comparison. *)
Lemma fp_decoder_slice_mismatch (w : word32) (off width shift len : N)
    (literal : bv width) :
  (shift + len <= width)%N ->
  bv_extract (off + shift) len w <> bv_extract shift len literal ->
  bv_extract off width w <> literal.
Proof.
  intros Hbounds Hdiff Heq. apply Hdiff.
  now rewrite <- (MemComposition.bv_extract_extract shift len off width 32 w Hbounds), Heq.
Qed.

(** A rejected candidate can constrain a slice that also contains a symbolic
    register number. Project onto its overlap with one of the fixed fields. *)
Local Ltac fp_sign_disjoint w off width lit field fieldwidth field_eq :=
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
  vm_compute in H; discriminate H.

Local Ltac fp_reject_slice opcode w off width lit :=
  first
    [ fp_sign_disjoint w off width lit 0%N 7%N opcode
    | fp_sign_disjoint w off width lit 12%N 3%N encode_fp_sign_funct3
    | fp_sign_disjoint w off width lit 25%N 7%N encode_fp_sign_funct7 ].

Local Lemma fp_decoder_word_opcode_mismatch (word literal : word32) :
  bv_extract 0 7 word = Z_to_bv 7 0x53 ->
  bv_extract 0 7 literal <> Z_to_bv 7 0x53 ->
  @eq_vec 32 word literal = false.
Proof.
  intros Hopcode Hliteral. apply eq_vec_false_iff.
  intros ->. contradiction.
Qed.

Local Lemma fp_sign_high_slice fmt op rd rs1 rs2 :
  @subrange_vec_dec 32 (encode_fp_sign fmt op rd rs1 rs2) 31 28 = Z_to_bv 4 2.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl. unfold to_word_idx.
  rewrite MachineWord.cast_idx_refl.
  change (bv_extract 28 4 (encode_fp_sign fmt op rd rs1 rs2) = Z_to_bv 4 2).
  pose proof (MemComposition.bv_extract_extract 3 4 25 7 32
    (encode_fp_sign fmt op rd rs1 rs2) ltac:(lia)) as H.
  change (bv_extract 3 4 (bv_extract 25 7 (encode_fp_sign fmt op rd rs1 rs2)) =
    bv_extract 28 4 (encode_fp_sign fmt op rd rs1 rs2)) in H.
  rewrite <- H, encode_fp_sign_funct7.
  destruct fmt; apply bv_eq; vm_compute; reflexivity.
Qed.

Local Lemma fp_sign_imm12_funct7_mismatch fmt op rd rs1 rs2 (literal : bv 12) :
  bv_extract 5 7 literal <> fp_sign_funct7 fmt ->
  @eq_vec 12 (@subrange_vec_dec 32 (encode_fp_sign fmt op rd rs1 rs2) 31 20) literal = false.
Proof.
  intro Hdiff. apply eq_vec_false_iff. rewrite sail_slice_imm12.
  apply (fp_decoder_slice_mismatch (encode_fp_sign fmt op rd rs1 rs2) 20 12 5 7
    literal ltac:(lia)).
  change (bv_extract 25 7 (encode_fp_sign fmt op rd rs1 rs2) <> bv_extract 5 7 literal).
  rewrite encode_fp_sign_funct7. congruence.
Qed.

Local Ltac fp_sign_reject_imm12 :=
  apply fp_sign_imm12_funct7_mismatch;
  let H := fresh "Hliteral" in
  intro H; apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H.

Local Ltac fp_decoder_false_test opcode :=
  first
  [ solve [rewrite (sail_low7 32), opcode;
      first [reflexivity | rewrite Bool.andb_false_r; reflexivity]]
  | lazymatch goal with
  | |- (?a && ?b)%bool = false =>
      apply Bool.andb_false_iff;
      first [right; fp_decoder_false_test opcode | left; fp_decoder_false_test opcode]
  | |- (?a || ?b)%bool = false =>
      apply Bool.orb_false_iff; split; fp_decoder_false_test opcode
  | |- @eq_vec ?width (@subrange_vec_dec 32 ?w ?high ?low) ?lit = false =>
      first [rewrite (sail_low7 32), opcode; reflexivity |
             rewrite fp_sign_high_slice; reflexivity |
             fp_sign_reject_imm12 |
             rewrite sail_slice_funct7, encode_fp_sign_funct7; reflexivity |
             rewrite sail_slice_funct3, encode_fp_sign_funct3; reflexivity |
        apply eq_vec_false_iff;
        let off := eval compute in (Z.to_N low) in
        let n := eval compute in (Z.to_N (high - low + 1)) in
        let Hslice := fresh "Hslice" in
        assert (Hslice : @subrange_vec_dec 32 w high low = bv_extract off n w)
          by (unfold subrange_vec_dec; rewrite autocast_refl; unfold to_word_idx;
              rewrite MachineWord.cast_idx_refl; reflexivity);
        rewrite Hslice;
        fp_reject_slice opcode w off n lit]
  | |- @eq_vec 32 ?w ?lit = false =>
      apply fp_decoder_word_opcode_mismatch; [apply opcode|];
      let H := fresh "Hliteral" in
      intro H; apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H
  | |- Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 ?w 6 0) = false =>
      rewrite (sail_low7 32), opcode; reflexivity
  | |- ?x = false =>
      first [rewrite (sail_low7 32), opcode; reflexivity |
             rewrite fp_sign_high_slice; reflexivity |
             fp_sign_reject_imm12 | reflexivity]
  end ].

Local Lemma fp_decoder_not_zicbop (w : word32) :
  bv_extract 0 7 w = Z_to_bv 7 0x53 ->
  @eq_vec 15 (@subrange_vec_dec 32 w 14 0) (Z_to_bv 15 0x6013) = false.
Proof.
  intro Hopcode. apply eq_vec_false_iff. rewrite (sail_low15 32).
  intro Heq. apply (f_equal (bv_extract 0 7)) in Heq.
  rewrite MemComposition.bv_extract_extract in Heq by lia.
  change (bv_extract 0 7 w = bv_extract 0 7 (Z_to_bv 15 0x6013)) in Heq.
  rewrite Hopcode in Heq.
  apply (f_equal bv_unsigned) in Heq. vm_compute in Heq. discriminate Heq.
Qed.

Local Opaque encode_fp_sign.

Local Lemma fp_sign_reject_candidate {A} (test : bool) (candidate : ST.M (option A))
    (rest : ST.M A) :
  test = false ->
  ST.Defs.bind (if test then candidate else ST.returnM None)
    (fun decoded => match decoded with Some value => ST.returnM value | None => rest end) = rest.
Proof. intros ->. reflexivity. Qed.

Local Ltac fp_decoder_peel_false opcode :=
  first
    [ lazymatch goal with
      | |- ST.Defs.bind (if ?test then ?yes else ST.returnM None)
            (fun w => match w with Some v => ST.returnM v | None => ?rest end) = _ =>
          refine (eq_trans (fp_sign_reject_candidate test yes rest ltac:(fp_decoder_false_test opcode)) _)
      end
    | lazymatch goal with
      | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
          refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
            ltac:(fp_decoder_false_test opcode)) _);
          try (etransitivity; [apply MulEquiv_DecodeFull.step_none_left |])
      end ].

Local Ltac fp_sign_skip_pause_lp :=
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

Local Ltac fp_start_decoder opcode :=
  unfold Sail.ext_decode, Sail.encdec_backwards; cbn beta zeta;
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
      refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
        ltac:(apply Bool.andb_false_iff; right; now apply fp_decoder_not_zicbop)) _);
      etransitivity; [apply MulEquiv_DecodeFull.step_none_left |]
  end;
  rewrite MulEquiv_DecodeFull.skip_disabled_ntl at 1;
  etransitivity; [apply MulEquiv_DecodeFull.step_none_left |];
  fp_sign_skip_pause_lp.

(** Any OP-FP word shares this prefix. The proof uses the opcode alone,
    before the generated candidates inspect the FP format and operation. *)
Definition scalar_fp_common_decoder_prefix (w : word32)
    (Hopcode : bv_extract 0 7 w = Z_to_bv 7 0x53) :
  {rest : ST.M ST.instruction | Sail.ext_decode w = rest}.
Proof.
  eexists. fp_start_decoder Hopcode. repeat (fp_decoder_peel_false Hopcode). reflexivity.
Defined.

Local Ltac fp_sign_use_common_prefix :=
  lazymatch goal with
  | |- Sail.ext_decode (encode_fp_sign ?fmt ?op ?rd ?rs1 ?rs2) = _ =>
      rewrite (proj2_sig (scalar_fp_common_decoder_prefix (encode_fp_sign fmt op rd rs1 rs2)
        (encode_fp_sign_opcode fmt op rd rs1 rs2)))
  end;
  lazymatch goal with
  | |- ?left = ?right =>
      let residual :=
        eval lazy beta iota zeta delta [scalar_fp_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.

(** The fixed format eliminates another shared sequence before the sign
    operation field selects one of the three variants. *)
Local Definition fp_sign_single_decoder_prefix op rd rs1 rs2 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_sign Fp32 op rd rs1 rs2) = rest}.
Proof.
  eexists.
  abstract (fp_sign_use_common_prefix; repeat (fp_decoder_peel_false encode_fp_sign_opcode);
    reflexivity).
Defined.

Local Definition fp_sign_double_decoder_prefix op rd rs1 rs2 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_sign Fp64 op rd rs1 rs2) = rest}.
Proof.
  eexists.
  abstract (fp_sign_use_common_prefix; repeat (fp_decoder_peel_false encode_fp_sign_opcode);
    reflexivity).
Defined.

Local Definition fp_sign_format_decoder_prefix fmt op rd rs1 rs2 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_sign fmt op rd rs1 rs2) = rest} :=
  match fmt as selected return
    {rest : ST.M ST.instruction | Sail.ext_decode (encode_fp_sign selected op rd rs1 rs2) = rest}
  with
  | Fp32 => fp_sign_single_decoder_prefix op rd rs1 rs2
  | Fp64 => fp_sign_double_decoder_prefix op rd rs1 rs2
  end.

Local Lemma fp_decoder_select_candidate {A B} (test : bool) (candidate other : ST.M A)
    (next : A -> ST.M B) :
  test = true ->
  ST.Defs.bind (if test then candidate else other) next = ST.Defs.bind candidate next.
Proof. intros ->. reflexivity. Qed.

Local Ltac fp_sign_match_candidate :=
  cbn [Sail.encdec_freg_backwards_matches];
  repeat first
    [ progress (rewrite sail_slice_funct7, encode_fp_sign_funct7)
    | progress (rewrite sail_slice_funct3, encode_fp_sign_funct3)
    | progress (rewrite (sail_low7 32), encode_fp_sign_opcode) ];
  reflexivity.

Local Ltac fp_sign_decode_prefix :=
  rewrite (proj2_sig (fp_sign_format_decoder_prefix _ _ _ _ _));
  lazymatch goal with
  | |- ?left = ?right =>
      let residual :=
        eval lazy beta iota zeta delta
          [fp_sign_format_decoder_prefix fp_sign_single_decoder_prefix
             fp_sign_double_decoder_prefix scalar_fp_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end;
  repeat (fp_decoder_peel_false encode_fp_sign_opcode);
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?candidate else ?other) ?next = _ =>
      let H := fresh "Hmatch" in
      assert (H : test = true) by
        (first [fp_sign_match_candidate | fail 1 "FSGNJ decoder stopped at candidate guard:" test]);
      refine (eq_trans (fp_decoder_select_candidate test candidate other next H) _);
      clear H; cbn beta iota zeta
  end.

(** The generated decoder takes the actual FPU-enable branch. The remaining
    alternatives are irrelevant once that branch returns a decoded word. *)
Local Definition scalar_fp_sign_shape fmt op rd rs1 rs2 : Prop :=
  let ins := scalar_fp_sign_instr fmt op rd rs1 rs2 in
  exists next : option ST.instruction -> ST.M ST.instruction,
    Sail.ext_decode (encode_fp_sign fmt op rd rs1 rs2) =
      ST.Defs.bind
        (ST.Defs.bind (scalar_fp_sign_guard fmt)
          (fun enabled => ST.returnM (if enabled then Some ins else None))) next /\
    next (Some ins) = ST.returnM ins.

Local Ltac prove_scalar_fp_sign_shape :=
  unfold scalar_fp_sign_shape; cbn beta zeta;
  (eexists; split; [|shelve]);
  fp_sign_decode_prefix;
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = ST.Defs.bind ?wanted _ =>
      let H := fresh "Hbranch" in
      assert (H : body = wanted) by
        (rewrite sail_slice_rs2, sail_slice_rs1, sail_slice_rd,
           encode_fp_sign_rs2, encode_fp_sign_rs1, encode_fp_sign_rd;
         reflexivity);
      rewrite H at 1; clear H; reflexivity
  end.

Local Lemma scalar_fp_sign_decoder_shape_S op rd rs1 rs2 :
  scalar_fp_sign_shape Fp32 op rd rs1 rs2.
Proof.
  destruct op.
  - prove_scalar_fp_sign_shape.
  - prove_scalar_fp_sign_shape.
  - prove_scalar_fp_sign_shape.
  Unshelve. all: reflexivity.
Qed.

Local Lemma scalar_fp_sign_decoder_shape_D op rd rs1 rs2 :
  scalar_fp_sign_shape Fp64 op rd rs1 rs2.
Proof.
  destruct op.
  - prove_scalar_fp_sign_shape.
  - prove_scalar_fp_sign_shape.
  - prove_scalar_fp_sign_shape.
  Unshelve. all: reflexivity.
Qed.

Local Lemma scalar_fp_sign_decoder_shape fmt op rd rs1 rs2 :
  scalar_fp_sign_shape fmt op rd rs1 rs2.
Proof.
  destruct fmt; [apply scalar_fp_sign_decoder_shape_S | apply scalar_fp_sign_decoder_shape_D].
Qed.

Theorem sail_decode_fp_sign_from_guard fallback s fmt op rd rs1 rs2 trace :
  sail_run (with_registers fallback) (scalar_fp_sign_guard fmt) s true s trace ->
  exists decode_trace,
    sail_run (with_registers fallback)
      (Sail.ext_decode (encode_fp_sign fmt op rd rs1 rs2)) s
      (scalar_fp_sign_instr fmt op rd rs1 rs2) s decode_trace.
Proof.
  intros Hguard.
  destruct (scalar_fp_sign_decoder_shape fmt op rd rs1 rs2)
    as (next & Heq & Hsuccess).
  rewrite Heq. eexists. eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hguard | constructor].
  - rewrite Hsuccess. constructor.
Qed.

Theorem sail_decode_fp_sign_agrees fallback h s fmt op rd rs1 rs2 :
  R_hart h s ->
  fp_enabled (hart_csr h) = true ->
  @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true ->
  (fmt = Fp64 ->
    @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true) ->
  exists trace, sail_run (with_registers fallback)
    (Sail.ext_decode (encode_fp_sign fmt op rd rs1 rs2)) s
    (scalar_fp_sign_instr fmt op rd rs1 rs2) s trace.
Proof.
  intros Hhart Hfs HF HD.
  destruct (scalar_fp_sign_guard_runs fallback h s fmt Hhart Hfs HF HD) as (trace & Hguard).
  eapply sail_decode_fp_sign_from_guard; eassumption.
Qed.

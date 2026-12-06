(** * Actual Sail decoding of all four symbolic RV64F/D raw move forms *)
From Stdlib Require Import Bool List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Decode Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  SailWordOps Bitfield MemComposition HartStateEquiv
  MachineRegisterEquiv MulEquiv_DecodeFull FloatEquiv_Dirty
  ScalarAccessFpSignEncoding ScalarAccessFpSignDecode ScalarAccessFpMoveEncoding
  ScalarAccessFpMoveState.

Open Scope Z_scope.

Local Ltac fp_move_field_cases finish :=
  first
    [ finish
    | match goal with
      | H : context [fp_move_funct7 ?fmt ?dir] |- _ =>
          try (is_var fmt; destruct fmt); try (is_var dir; destruct dir); finish
      | H : context [fp_move_imm12 ?fmt ?dir] |- _ =>
          try (is_var fmt; destruct fmt); try (is_var dir; destruct dir); finish
      end
    | match goal with
      | |- context [fp_move_funct7 ?fmt ?dir] =>
          try (is_var fmt; destruct fmt); try (is_var dir; destruct dir); finish
      | |- context [fp_move_imm12 ?fmt ?dir] =>
          try (is_var fmt; destruct fmt); try (is_var dir; destruct dir); finish
      end ].

Local Ltac fp_move_unsigned_contradiction H :=
  fp_move_field_cases ltac:(vm_compute in H; discriminate H).

Local Ltac fp_move_literal_false :=
  fp_move_field_cases ltac:(reflexivity).

(** A rejected candidate can constrain a slice that also contains a symbolic
    register number. Project onto its overlap with one of the fixed fields. *)
Local Ltac fp_move_disjoint w off width lit field fieldwidth field_eq :=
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
  fp_move_unsigned_contradiction H.

Local Ltac fp_move_reject_slice opcode w off width lit :=
  first
    [ fp_move_disjoint w off width lit 0%N 7%N opcode
    | fp_move_disjoint w off width lit 12%N 3%N encode_fp_move_funct3
    | fp_move_disjoint w off width lit 20%N 12%N encode_fp_move_imm12 ].

Local Lemma fp_move_word_opcode_mismatch (word literal : word32) :
  bv_extract 0 7 word = Z_to_bv 7 0x53 ->
  bv_extract 0 7 literal <> Z_to_bv 7 0x53 ->
  @eq_vec 32 word literal = false.
Proof.
  intros Hopcode Hliteral. apply eq_vec_false_iff.
  intros ->. contradiction.
Qed.

Local Lemma fp_move_imm12_funct7_mismatch fmt from_x rd rs1 (literal : bv 12) :
  bv_extract 5 7 literal <> fp_move_funct7 fmt from_x ->
  @eq_vec 12 (@subrange_vec_dec 32 (encode_fp_move fmt from_x rd rs1) 31 20) literal = false.
Proof.
  intro Hdiff. apply eq_vec_false_iff. rewrite sail_slice_imm12.
  apply (fp_decoder_slice_mismatch (encode_fp_move fmt from_x rd rs1) 20 12 5 7
    literal ltac:(lia)).
  change (bv_extract 25 7 (encode_fp_move fmt from_x rd rs1) <> bv_extract 5 7 literal).
  rewrite encode_fp_move_funct7. congruence.
Qed.

Local Ltac fp_move_reject_imm12 :=
  apply fp_move_imm12_funct7_mismatch;
  let H := fresh "Hliteral" in
  intro H; apply (f_equal bv_unsigned) in H; fp_move_unsigned_contradiction H.

Local Ltac fp_move_false_test opcode :=
  first
  [ solve [rewrite (sail_low7 32), opcode;
      first [reflexivity | rewrite Bool.andb_false_r; reflexivity]]
  | lazymatch goal with
  | |- (?a && ?b)%bool = false =>
      apply Bool.andb_false_iff;
      first [right; fp_move_false_test opcode | left; fp_move_false_test opcode]
  | |- (?a || ?b)%bool = false =>
      apply Bool.orb_false_iff; split; fp_move_false_test opcode
  | |- @eq_vec ?width (@subrange_vec_dec 32 ?w ?high ?low) ?lit = false =>
      first [rewrite (sail_low7 32), opcode; reflexivity |
             fp_move_reject_imm12 |
             rewrite sail_slice_funct7, encode_fp_move_funct7; fp_move_literal_false |
             rewrite sail_slice_funct3, encode_fp_move_funct3; fp_move_literal_false |
        apply eq_vec_false_iff;
        let off := eval compute in (Z.to_N low) in
        let n := eval compute in (Z.to_N (high - low + 1)) in
        let Hslice := fresh "Hslice" in
        assert (Hslice : @subrange_vec_dec 32 w high low = bv_extract off n w)
          by (unfold subrange_vec_dec; rewrite autocast_refl; unfold to_word_idx;
              rewrite MachineWord.cast_idx_refl; reflexivity);
        rewrite Hslice;
        fp_move_reject_slice opcode w off n lit]
  | |- @eq_vec 32 ?w ?lit = false =>
      apply fp_move_word_opcode_mismatch; [apply opcode|];
      let H := fresh "Hliteral" in
      intro H; apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H
  | |- Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 ?w 6 0) = false =>
      rewrite (sail_low7 32), opcode; reflexivity
  | |- ?x = false =>
      first [rewrite (sail_low7 32), opcode; reflexivity |
             fp_move_reject_imm12 | reflexivity]
  end ].

Local Opaque encode_fp_move.

Local Lemma fp_move_reject_candidate {A} (test : bool) (candidate : ST.M (option A))
    (rest : ST.M A) :
  test = false ->
  ST.Defs.bind (if test then candidate else ST.returnM None)
    (fun decoded => match decoded with Some value => ST.returnM value | None => rest end) = rest.
Proof. intros ->. reflexivity. Qed.

Local Ltac fp_move_peel_false opcode :=
  first
    [ lazymatch goal with
      | |- ST.Defs.bind (if ?test then ?yes else ST.returnM None)
            (fun w => match w with Some v => ST.returnM v | None => ?rest end) = _ =>
          refine (eq_trans (fp_move_reject_candidate test yes rest ltac:(fp_move_false_test opcode)) _)
      end
    | lazymatch goal with
      | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
          refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
            ltac:(fp_move_false_test opcode)) _);
          try (etransitivity; [apply MulEquiv_DecodeFull.step_none_left |])
      end ].

Local Ltac fp_move_use_common_prefix :=
  lazymatch goal with
  | |- Sail.ext_decode (encode_fp_move ?fmt ?from_x ?rd ?rs1) = _ =>
      rewrite (proj2_sig (scalar_fp_common_decoder_prefix (encode_fp_move fmt from_x rd rs1)
        (encode_fp_move_opcode fmt from_x rd rs1)))
  end;
  lazymatch goal with
  | |- ?left = ?right =>
      let residual :=
        eval lazy beta iota zeta delta [scalar_fp_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.

(** The fixed high twelve bits reject preceding OP-FP alternatives even with
    symbolic floating-point register fields. *)
Local Definition fp_move_single_decoder_prefix from_x rd rs1 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_move Fp32 from_x rd rs1) = rest}.
Proof.
  eexists.
  abstract (fp_move_use_common_prefix; repeat (fp_move_peel_false encode_fp_move_opcode);
    reflexivity).
Defined.

Local Definition fp_move_double_decoder_prefix from_x rd rs1 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_move Fp64 from_x rd rs1) = rest}.
Proof.
  eexists.
  abstract (fp_move_use_common_prefix; repeat (fp_move_peel_false encode_fp_move_opcode);
    reflexivity).
Defined.

Local Definition fp_move_format_decoder_prefix fmt from_x rd rs1 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_move fmt from_x rd rs1) = rest} :=
  match fmt as selected return
    {rest : ST.M ST.instruction | Sail.ext_decode (encode_fp_move selected from_x rd rs1) = rest}
  with
  | Fp32 => fp_move_single_decoder_prefix from_x rd rs1
  | Fp64 => fp_move_double_decoder_prefix from_x rd rs1
  end.

Local Lemma fp_move_select_candidate {A B} (test : bool) (candidate other : ST.M A)
    (next : A -> ST.M B) :
  test = true ->
  ST.Defs.bind (if test then candidate else other) next = ST.Defs.bind candidate next.
Proof. intros ->. reflexivity. Qed.

Local Ltac fp_move_match_candidate :=
  cbn [Sail.encdec_freg_backwards_matches];
  rewrite MulEquiv_DecodeFull.reg_decoding_matches;
  repeat first
    [ progress (rewrite sail_slice_imm12, encode_fp_move_imm12)
    | progress (rewrite sail_slice_funct3, encode_fp_move_funct3)
    | progress (rewrite (sail_low7 32), encode_fp_move_opcode) ];
  reflexivity.

Local Ltac fp_move_decode_prefix :=
  rewrite (proj2_sig (fp_move_format_decoder_prefix _ _ _ _));
  lazymatch goal with
  | |- ?left = ?right =>
      let residual :=
        eval lazy beta iota zeta delta
          [fp_move_format_decoder_prefix fp_move_single_decoder_prefix
             fp_move_double_decoder_prefix scalar_fp_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end;
  repeat (fp_move_peel_false encode_fp_move_opcode);
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?candidate else ?other) ?next = _ =>
      let H := fresh "Hmatch" in
      assert (H : test = true) by
        (first [fp_move_match_candidate | fail 1 "FMV decoder stopped at candidate guard:" test]);
      refine (eq_trans (fp_move_select_candidate test candidate other next H) _);
      clear H; cbn beta iota zeta
  end.

Definition scalar_fp_move_sail_instr fmt (from_x : bool) (rd rs1 : bv 5) : ST.instruction :=
  if from_x then scalar_fp_move_from_x_sail_instr fmt rd rs1
  else scalar_fp_move_to_x_sail_instr fmt rd rs1.

Definition scalar_fp_move_guard (fmt : FpWidth) : ST.M bool :=
  match fmt with
  | Fp32 => Sail.currentlyEnabled ST.Ext_F
  | Fp64 => ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_D) (ST.returnM true)
  end.

Lemma scalar_fp_move_guard_runs fallback h s fmt :
  R_hart h s ->
  fp_enabled (hart_csr h) = true ->
  @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true ->
  (fmt = Fp64 ->
    @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true) ->
  exists trace, sail_run (with_registers fallback) (scalar_fp_move_guard fmt) s true s trace.
Proof.
  intros Hrel Henabled HF HD.
  assert (Hfs : @neq_vec 2 (Sail._get_Mstatus_FS (ST.register_lookup fp_mstatus_reg s))
      ('b"00") = true).
  { pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)) as Hstatus.
    unfold fp_mstatus_reg. rewrite Hstatus.
    now apply ScalarAccessFpSignEncoding.scalar_fp_mstatus_fs_guard. }
  assert (Hpriv : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false).
  { change (Sail.privLevel_is_virtual (ST.register_lookup SailPostlude.sail_priv_reg s) = false).
    pose proof (R_hart_privilege _ _ Hrel) as Hp. unfold R_privilege in Hp.
    rewrite Hp. destruct (hart_priv h); reflexivity. }
  destruct (ScalarAccessFpSignEncoding.scalar_fp_currently_enabled_F_runs
    fallback s HF Hfs Hpriv) as (tf & HrunF).
  destruct fmt; [now exists tf|].
  specialize (HD eq_refl).
  assert (HrunD : exists trace, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_D) s true s trace).
  { rewrite ScalarAccessFpSignEncoding.scalar_fp_currently_enabled_D_shape.
    destruct (SailPostlude.sail_read_reg_runs fallback s SailPostlude.sail_misa_reg) as (td & HreadD).
    eexists. eapply sail_run_bind; [exact HreadD|].
    cbn beta. rewrite HD. exact HrunF. }
  destruct HrunD as (td & Hd).
  unfold scalar_fp_move_guard, ST.Defs.and_boolM.
  eexists. eapply sail_run_bind; [exact Hd|constructor].
Qed.

(** The generated decoder takes the actual FPU-enable branch. The remaining
    alternatives are irrelevant once that branch returns a decoded word. *)
Local Definition scalar_fp_move_shape fmt from_x rd rs1 : Prop :=
  let ins := scalar_fp_move_sail_instr fmt from_x rd rs1 in
  exists next : option ST.instruction -> ST.M ST.instruction,
    Sail.ext_decode (encode_fp_move fmt from_x rd rs1) =
      ST.Defs.bind
        (ST.Defs.bind (scalar_fp_move_guard fmt)
          (fun enabled => ST.returnM (if enabled then Some ins else None))) next /\
    next (Some ins) = ST.returnM ins.

Local Ltac prove_scalar_fp_move_shape :=
  unfold scalar_fp_move_shape; cbn beta zeta;
  (eexists; split; [|shelve]);
  fp_move_decode_prefix;
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = ST.Defs.bind ?wanted _ =>
      let H := fresh "Hbranch" in
      assert (H : body = wanted) by
        (rewrite sail_slice_rs1, sail_slice_rd, encode_fp_move_rs1, encode_fp_move_rd;
         rewrite MulEquiv_DecodeFull.reg_decoding_id;
         reflexivity);
      rewrite H at 1; clear H; reflexivity
  end.

Local Lemma scalar_fp_move_decoder_shape fmt from_x rd rs1 :
  scalar_fp_move_shape fmt from_x rd rs1.
Proof.
  destruct fmt, from_x.
  - prove_scalar_fp_move_shape.
  - prove_scalar_fp_move_shape.
  - prove_scalar_fp_move_shape.
  - prove_scalar_fp_move_shape.
  Unshelve. all: reflexivity.
Qed.

Theorem sail_decode_fp_move_from_guard fallback s fmt from_x rd rs1 trace :
  sail_run (with_registers fallback) (scalar_fp_move_guard fmt) s true s trace ->
  exists decode_trace,
    sail_run (with_registers fallback)
      (Sail.ext_decode (encode_fp_move fmt from_x rd rs1)) s
      (scalar_fp_move_sail_instr fmt from_x rd rs1) s decode_trace.
Proof.
  intros Hguard.
  destruct (scalar_fp_move_decoder_shape fmt from_x rd rs1)
    as (next & Heq & Hsuccess).
  rewrite Heq. eexists. eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hguard | constructor].
  - rewrite Hsuccess. constructor.
Qed.

Theorem sail_decode_fp_move_agrees fallback h s fmt from_x rd rs1 :
  R_hart h s ->
  fp_enabled (hart_csr h) = true ->
  @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true ->
  (fmt = Fp64 ->
    @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true) ->
  exists trace, sail_run (with_registers fallback)
    (Sail.ext_decode (encode_fp_move fmt from_x rd rs1)) s
    (scalar_fp_move_sail_instr fmt from_x rd rs1) s trace.
Proof.
  intros Hhart Hfs HF HD.
  destruct (scalar_fp_move_guard_runs fallback h s fmt Hhart Hfs HF HD) as (trace & Hguard).
  eapply sail_decode_fp_move_from_guard; eassumption.
Qed.

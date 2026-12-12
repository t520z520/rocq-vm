(** * Generated FLW, FLD, FSW and FSD decode for symbolic raw instructions *)
From Stdlib Require Import Bool List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Decode Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailWordOps
  SailPostlude HartStateEquiv FloatEquiv_Dirty MachineRegisterEquiv MemComposition MulEquiv_DecodeFull ScalarAccessRawFpMemoryEncoding
  ScalarAccessFpSignEncoding ScalarAccessFpSignDecode ScalarAccessFpLoadExecution ScalarAccessFpStoreExecution
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessPmaRangeComposition.

Open Scope Z_scope.

Local Ltac fp_load_disjoint w off width lit opcode :=
  let n := eval compute in (N.min (off + width)%N 7%N - off)%N in
  lazymatch n with N0 => fail 0 | _ => idtac end;
  apply (fp_decoder_slice_mismatch w off width 0%N n lit ltac:(lia));
  let H := fresh "Hcandidate" in
  intro H;
  change (bv_extract off n w = bv_extract 0 n lit) in H;
  pose proof (MemComposition.bv_extract_extract off n 0 7 32 w ltac:(lia)) as Heq;
  let off := eval compute in off in
  change (bv_extract off n (bv_extract 0 7 w) = bv_extract off n w) in Heq;
  rewrite <- Heq, opcode in H;
  apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H.

Local Lemma fp_load_not_utype raw :
  bv_extract 0 7 raw = Z_to_bv 7 0x07 ->
  Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 raw 6 0) = false.
Proof. intro H. rewrite (sail_low7 32), H. reflexivity. Qed.

Local Lemma fp_store_not_utype raw :
  bv_extract 0 7 raw = Z_to_bv 7 0x27 ->
  Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 raw 6 0) = false.
Proof. intro H. rewrite (sail_low7 32), H. reflexivity. Qed.

Local Lemma fp_load_word_opcode_mismatch (word literal : word32) (op : bv 7) :
  bv_extract 0 7 word = op ->
  bv_extract 0 7 literal <> op ->
  @eq_vec 32 word literal = false.
Proof. intros Hopcode Hliteral. apply eq_vec_false_iff. intros ->. contradiction. Qed.

Local Ltac fp_load_false opcode :=
  first
  [ solve [apply Bool.andb_false_iff; right; first [exact (fp_load_not_utype _ opcode) | exact (fp_store_not_utype _ opcode)]]
  | solve [rewrite (sail_low7 32), opcode;
      first [reflexivity | rewrite Bool.andb_false_r; reflexivity]]
  | lazymatch goal with
    | |- (?a && ?b)%bool = false =>
        apply Bool.andb_false_iff; first [right; fp_load_false opcode | left; fp_load_false opcode]
    | |- (?a || ?b)%bool = false =>
        apply Bool.orb_false_iff; split; fp_load_false opcode
    | |- @eq_vec ?width (@subrange_vec_dec 32 ?w ?high ?low) ?lit = false =>
        apply eq_vec_false_iff;
        let off := eval compute in (Z.to_N low) in
        let n := eval compute in (Z.to_N (high - low + 1)) in
        let Hslice := fresh "Hslice" in
        assert (Hslice : @subrange_vec_dec 32 w high low = bv_extract off n w)
          by (unfold subrange_vec_dec; rewrite autocast_refl; unfold to_word_idx;
              rewrite MachineWord.cast_idx_refl; reflexivity);
        rewrite Hslice; fp_load_disjoint w off n lit opcode
    | |- @eq_vec ?width ?w ?lit = false =>
        eapply fp_load_word_opcode_mismatch; [exact opcode|];
        let H := fresh "Hword" in
        intro H; apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H
    | |- Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 ?w 6 0) = false =>
        rewrite (sail_low7 32), opcode; reflexivity
    | |- ?x = false => rewrite (sail_low7 32), opcode; reflexivity
    end ].

Local Lemma fp_load_reject_candidate {A} (test : bool) (candidate : ST.M (option A))
    (rest : ST.M A) :
  test = false ->
  ST.Defs.bind (if test then candidate else ST.returnM None)
    (fun decoded => match decoded with Some value => ST.returnM value | None => rest end) = rest.
Proof. intros ->. reflexivity. Qed.

Local Ltac fp_load_peel_false opcode :=
  first
    [ lazymatch goal with
      | |- ST.Defs.bind (if ?test then ?yes else ST.returnM None)
            (fun w => match w with Some v => ST.returnM v | None => ?rest end) = _ =>
          refine (eq_trans (fp_load_reject_candidate test yes rest ltac:(fp_load_false opcode)) _)
      end
    | lazymatch goal with
      | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
          refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
            ltac:(fp_load_false opcode)) _);
          try (etransitivity; [apply MulEquiv_DecodeFull.step_none_left |])
      end ].

Local Ltac fp_load_skip_pause_lp :=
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

Local Ltac fp_load_start_decoder opcode :=
  unfold Sail.ext_decode, Sail.encdec_backwards; cbn beta zeta;
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
      refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
        ltac:(apply Bool.andb_false_iff; right; fp_load_false opcode)) _);
      etransitivity; [apply MulEquiv_DecodeFull.step_none_left |]
  end;
  rewrite MulEquiv_DecodeFull.skip_disabled_ntl at 1;
  etransitivity; [apply MulEquiv_DecodeFull.step_none_left |];
  fp_load_skip_pause_lp.

Local Definition fp_load_decoder_prefix (raw : word32)
    (Hopcode : bv_extract 0 7 raw = Z_to_bv 7 0x07) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists. fp_load_start_decoder Hopcode. repeat (fp_load_peel_false Hopcode). reflexivity.
Defined.

Local Lemma fp_load_slices raw fmt :
  bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
  @subrange_vec_dec 32 raw 14 14 = ('b"0") /\
  @subrange_vec_dec 32 raw 13 12 = Z_to_bv 2 (match fmt with Fp32 => 2 | Fp64 => 3 end).
Proof.
  intro Hwidth.
  assert (Htop : @subrange_vec_dec 32 raw 14 14 = bv_extract 14 1 raw).
  { unfold subrange_vec_dec. rewrite autocast_refl. unfold to_word_idx.
    rewrite MachineWord.cast_idx_refl. reflexivity. }
  assert (Hlow : @subrange_vec_dec 32 raw 13 12 = bv_extract 12 2 raw).
  { unfold subrange_vec_dec. rewrite autocast_refl. unfold to_word_idx.
    rewrite MachineWord.cast_idx_refl. reflexivity. }
  rewrite Htop, Hlow.
  pose proof (MemComposition.bv_extract_extract 2 1 12 3 32 raw ltac:(lia)) as Htop_extract.
  pose proof (MemComposition.bv_extract_extract 0 2 12 3 32 raw ltac:(lia)) as Hlow_extract.
  change (bv_extract 2 1 (bv_extract 12 3 raw) = bv_extract 14 1 raw) in Htop_extract.
  change (bv_extract 0 2 (bv_extract 12 3 raw) = bv_extract 12 2 raw) in Hlow_extract.
  rewrite <- Htop_extract, <- Hlow_extract.
  rewrite Hwidth. destruct fmt; split; reflexivity.
Qed.

Local Lemma fp_load_select_candidate {A B} (test : bool) (candidate other : ST.M A)
    (next : A -> ST.M B) :
  test = true ->
  ST.Defs.bind (if test then candidate else other) next = ST.Defs.bind candidate next.
Proof. intros ->. reflexivity. Qed.

Local Lemma fp_load_decode_shape raw fmt
    (Hopcode : bv_extract 0 7 raw = Z_to_bv 7 0x07)
    (Hwidth : bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt) :
  let ins := scalar_sail_fp_load fmt (bv_extract 20 12 raw) (bv_extract 15 5 raw) (bv_extract 7 5 raw) in
  exists next : option ST.instruction -> ST.M ST.instruction,
    Sail.ext_decode raw =
      ST.Defs.bind
        (ST.Defs.bind (Sail.float_load_store_width_supported (scalar_fp_mem_width fmt))
          (fun enabled => ST.returnM (if enabled then Some ins else None))) next /\
    next (Some ins) = ST.returnM ins.
Proof.
  cbn beta zeta. eexists; split; [|shelve].
  destruct (fp_load_slices raw fmt Hwidth) as (Htop & Hlow).
  rewrite (proj2_sig (fp_load_decoder_prefix raw Hopcode)).
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta [fp_load_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?candidate else ?other) ?next = _ =>
      let H := fresh "Hmatch" in
      assert (H : test = true) by
        (rewrite MulEquiv_DecodeFull.reg_decoding_matches, (sail_low7 32), Hopcode, Htop, Hlow;
         destruct fmt; reflexivity);
      refine (eq_trans (fp_load_select_candidate test candidate other next H) _);
      clear H; cbn beta iota zeta
  end.
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = ST.Defs.bind ?wanted _ =>
      let H := fresh "Hbranch" in
      assert (H : body = wanted) by
        (rewrite Hlow, sail_slice_rs1, sail_slice_rd, sail_slice_imm12,
           MulEquiv_DecodeFull.reg_decoding_id; destruct fmt; reflexivity);
      rewrite H at 1; clear H; reflexivity
  end.
  Unshelve. all: reflexivity.
Qed.

Theorem scalar_sail_decode_fp_load_from_width_guard {S} (handle : effect_handler_on S)
    s raw fmt width_trace :
  bv_extract 0 7 raw = Z_to_bv 7 0x07 ->
  bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
  sail_run handle (Sail.float_load_store_width_supported (scalar_fp_mem_width fmt))
    s true s width_trace ->
  exists trace,
    sail_run handle (Sail.ext_decode raw) s
      (scalar_sail_fp_load fmt (bv_extract 20 12 raw) (bv_extract 15 5 raw)
        (bv_extract 7 5 raw)) s trace.
Proof.
  intros Hopcode Hwidth Hguard.
  destruct (fp_load_decode_shape raw fmt Hopcode Hwidth) as (next & Heq & Hsuccess).
  rewrite Heq. eexists. eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hguard|constructor].
  - rewrite Hsuccess. constructor.
Qed.


Lemma scalar_sail_fp_load_width_guard_runs fallback h s fmt :
  R_hart h s ->
  fp_enabled (hart_csr h) = true ->
  @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true ->
  (fmt = Fp64 ->
    @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true) ->
  exists trace, sail_run (with_registers fallback)
    (Sail.float_load_store_width_supported (scalar_fp_mem_width fmt)) s true s trace.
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
  destruct (ScalarAccessFpSignEncoding.scalar_fp_currently_enabled_F_runs fallback s HF Hfs Hpriv)
    as (tf & HrunF).
  destruct fmt; [eauto|].
  specialize (HD eq_refl).
  change (exists trace, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_D) s true s trace).
  rewrite ScalarAccessFpSignEncoding.scalar_fp_currently_enabled_D_shape.
  destruct (sail_read_reg_runs fallback s SailPostlude.sail_misa_reg) as (td & HreadD).
  eexists. eapply sail_run_bind; [exact HreadD|].
  cbn beta. rewrite HD. exact HrunF.
Qed.

Theorem scalar_sail_decode_fp_load_on_board board mem h s raw fmt :
  R_hart h s ->
  fp_enabled (hart_csr h) = true ->
  @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true ->
  (fmt = Fp64 ->
    @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true) ->
  bv_extract 0 7 raw = Z_to_bv 7 0x07 ->
  bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
  exists trace,
    sail_run (sail_scalar_physical_effects board) (Sail.ext_decode raw) (s, mem)
      (scalar_sail_fp_load fmt (bv_extract 20 12 raw) (bv_extract 15 5 raw)
        (bv_extract 7 5 raw)) (s, mem) trace.
Proof.
  intros Hhart Henabled HF HD Hopcode Hwidth.
  destruct (scalar_sail_fp_load_width_guard_runs reject_effects h s fmt Hhart Henabled HF HD)
    as (width_trace & Hguard).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hguard) as Hphysical.
  exact (scalar_sail_decode_fp_load_from_width_guard _ _ _ _ _ Hopcode Hwidth Hphysical).
Qed.

Local Definition fp_store_decoder_prefix (raw : word32)
    (Hopcode : bv_extract 0 7 raw = Z_to_bv 7 0x27) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists. fp_load_start_decoder Hopcode. repeat (fp_load_peel_false Hopcode). reflexivity.
Defined.

Local Lemma fp_store_slice_imm_hi (raw : word32) :
  @subrange_vec_dec 32 raw 31 25 = bv_extract 25 7 raw.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl. unfold to_word_idx.
  rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Local Lemma fp_store_decode_shape raw fmt
    (Hopcode : bv_extract 0 7 raw = Z_to_bv 7 0x27)
    (Hwidth : bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt) :
  let ins := scalar_sail_fp_store fmt (bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw))
        (bv_extract 15 5 raw) (bv_extract 20 5 raw) in
  exists next : option ST.instruction -> ST.M ST.instruction,
    Sail.ext_decode raw =
      ST.Defs.bind
        (ST.Defs.bind (Sail.float_load_store_width_supported (scalar_fp_mem_width fmt))
          (fun enabled => ST.returnM (if enabled then Some ins else None))) next /\
    next (Some ins) = ST.returnM ins.
Proof.
  cbn beta zeta. eexists; split; [|shelve].
  destruct (fp_load_slices raw fmt Hwidth) as (Htop & Hlow).
  rewrite (proj2_sig (fp_store_decoder_prefix raw Hopcode)).
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta [fp_store_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?candidate else ?other) ?next = _ =>
      let H := fresh "Hmatch" in
      assert (H : test = true) by
        (rewrite MulEquiv_DecodeFull.reg_decoding_matches, (sail_low7 32), Hopcode, Htop, Hlow;
         destruct fmt; reflexivity);
      refine (eq_trans (fp_load_select_candidate test candidate other next H) _);
      clear H; cbn beta iota zeta
  end.
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = ST.Defs.bind ?wanted _ =>
      let H := fresh "Hbranch" in
      assert (H : body = wanted) by
        (rewrite Hlow, sail_slice_rs1, sail_slice_rd, sail_slice_rs2, fp_store_slice_imm_hi,
           MulEquiv_DecodeFull.reg_decoding_id; destruct fmt; reflexivity);
      rewrite H at 1; clear H; reflexivity
  end.
  Unshelve. all: reflexivity.
Qed.

Theorem scalar_sail_decode_fp_store_from_width_guard {S} (handle : effect_handler_on S)
    s raw fmt width_trace :
  bv_extract 0 7 raw = Z_to_bv 7 0x27 ->
  bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
  sail_run handle (Sail.float_load_store_width_supported (scalar_fp_mem_width fmt))
    s true s width_trace ->
  exists trace,
    sail_run handle (Sail.ext_decode raw) s
      (scalar_sail_fp_store fmt (bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw))
        (bv_extract 15 5 raw) (bv_extract 20 5 raw)) s trace.
Proof.
  intros Hopcode Hwidth Hguard.
  destruct (fp_store_decode_shape raw fmt Hopcode Hwidth) as (next & Heq & Hsuccess).
  rewrite Heq. eexists. eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hguard|constructor].
  - rewrite Hsuccess. constructor.
Qed.


Theorem scalar_sail_decode_fp_store_on_board board mem h s raw fmt :
  R_hart h s ->
  fp_enabled (hart_csr h) = true ->
  @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true ->
  (fmt = Fp64 ->
    @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true) ->
  bv_extract 0 7 raw = Z_to_bv 7 0x27 ->
  bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
  exists trace,
    sail_run (sail_scalar_physical_effects board) (Sail.ext_decode raw) (s, mem)
      (scalar_sail_fp_store fmt (bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw))
        (bv_extract 15 5 raw) (bv_extract 20 5 raw)) (s, mem) trace.
Proof.
  intros Hhart Henabled HF HD Hopcode Hwidth.
  destruct (scalar_sail_fp_load_width_guard_runs reject_effects h s fmt Hhart Henabled HF HD)
    as (width_trace & Hguard).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hguard) as Hphysical.
  exact (scalar_sail_decode_fp_store_from_width_guard _ _ _ _ _ Hopcode Hwidth Hphysical).
Qed.

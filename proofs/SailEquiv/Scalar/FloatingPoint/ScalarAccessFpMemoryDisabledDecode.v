(** * Generated illegal decode for floating-point memory instructions with FS off *)
From Stdlib Require Import Bool List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Decode Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailWordOps
  SailPostlude HartStateEquiv FloatEquiv_Dirty MachineRegisterEquiv MemComposition MulEquiv_DecodeFull ScalarAccessRawFpMemoryEncoding
  ScalarAccessFpSignEncoding ScalarAccessFpSignDecode ScalarAccessFpLoadExecution ScalarAccessFpStoreExecution
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  ScalarAccessBoardFenceIGeneratedPrefix.

From RocqVMProofs.SailEquiv Require ScalarAccessFpLoadDecode.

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

Local Ltac fp_load_false opcode :=
  first
  [ solve [apply Bool.andb_false_iff; right; first [exact (ScalarAccessFpLoadDecode.fp_load_not_utype _ opcode) | exact (ScalarAccessFpLoadDecode.fp_store_not_utype _ opcode)]]
  | solve [rewrite (sail_low7 32), opcode;
      first [reflexivity | rewrite Bool.andb_false_r; reflexivity]]
  | solve [match goal with
        | Hwidth : bv_extract 12 3 ?raw = scalar_fp_mem_funct3 ?fmt
          |- context [@subrange_vec_dec 32 ?raw 14 12] =>
            let Hfunct := fresh in
            assert (Hfunct : @subrange_vec_dec 32 raw 14 12 = bv_extract 12 3 raw)
              by (unfold subrange_vec_dec; rewrite autocast_refl; unfold to_word_idx;
                  rewrite MachineWord.cast_idx_refl; reflexivity);
            rewrite Hfunct, Hwidth; destruct fmt; reflexivity
        end]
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
        eapply ScalarAccessFpLoadDecode.fp_load_word_opcode_mismatch; [exact opcode|];
        let H := fresh "Hword" in
        intro H; apply (f_equal bv_unsigned) in H; vm_compute in H; discriminate H
    | |- Sail.encdec_uop_backwards_matches (@subrange_vec_dec 32 ?w 6 0) = false =>
        rewrite (sail_low7 32), opcode; reflexivity
    | |- ?x = false => rewrite (sail_low7 32), opcode; reflexivity
    end ].

Local Ltac fp_load_peel_false opcode :=
  first
    [ lazymatch goal with
      | |- ST.Defs.bind (if ?test then ?yes else ST.returnM None)
            (fun w => match w with Some v => ST.returnM v | None => ?rest end) = _ =>
          refine (eq_trans (ScalarAccessFpLoadDecode.fp_load_reject_candidate test yes rest ltac:(fp_load_false opcode)) _)
      end
    | lazymatch goal with
      | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
          refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain test yes no k
            ltac:(fp_load_false opcode)) _);
          try (etransitivity; [apply MulEquiv_DecodeFull.step_none_left |])
      end ].

Local Lemma fp_memory_skip_pure_guard {A} guard test (k : bool -> ST.M A) :
  guard = ST.returnM false \/
    (guard = ST.returnM true /\ test = false) ->
  ST.Defs.bind (ST.Defs.and_boolM guard (ST.returnM test)) k = k false.
Proof. intros [-> | [-> ->]]; reflexivity. Qed.

Local Lemma fp_memory_skip_pure_bind {A} guard value (k : bool -> ST.M A) :
  guard = ST.returnM value -> ST.Defs.bind guard k = k value.
Proof. intros ->. reflexivity. Qed.

Local Ltac fp_memory_reject_guard opcode ext test k :=
  constr:(fp_memory_skip_pure_guard (Sail.currentlyEnabled ext) test k
    ltac:(first [left; reflexivity | right; split; [reflexivity | fp_load_false opcode]])).

Local Ltac fp_memory_skip_vector_candidate opcode :=
  lazymatch goal with
  | Hwidth : bv_extract 12 3 ?raw = Z_to_bv 3 (if ?half then 1 else 0)
    |- ST.Defs.bind (if ?test then ?candidate else ST.returnM None)
         (fun w => match w with Some v => ST.returnM v | None => ?rest end) = _ =>
      lazymatch test with
      | context [@subrange_vec_dec 32 raw 14 12] =>
        let Hfunct := fresh "Hfunct" in
        let Hreject := fresh "Hreject" in
        assert (Hfunct : @subrange_vec_dec 32 raw 14 12 = bv_extract 12 3 raw)
          by (unfold subrange_vec_dec; rewrite autocast_refl; unfold to_word_idx;
              rewrite MachineWord.cast_idx_refl; reflexivity);
        assert (Hreject : (if test then candidate else ST.returnM None) = ST.returnM None)
          by (rewrite Hfunct, Hwidth;
              try (rewrite (sail_low7 32), opcode); destruct half;
              [ try change (Sail.encdec_vlewidth_backwards_matches (Z_to_bv 3 1)) with false;
                try change (@eq_vec 3 (Z_to_bv 3 1) (Z_to_bv 3 0)) with false;
                repeat rewrite Bool.andb_false_r; repeat rewrite Bool.andb_false_l; reflexivity
              | rewrite MulEquiv_DecodeFull.reg_decoding_id;
                try unfold Sail.encdec_indexed_mop_backwards;
                try unfold Sail.encdec_indexed_mop_backwards_matches;
                try unfold Sail.encdec_nfields_pow2_forwards;
                try unfold Sail.encdec_nfields_pow2_forwards_matches;
                repeat match goal with
                | |- context [@eq_vec 2 (@subrange_vec_dec 32 raw 27 26) ?lit] =>
                    destruct (@eq_vec 2 (@subrange_vec_dec 32 raw 27 26) lit)
                | |- context [@eq_vec 3 (@subrange_vec_dec 32 raw 31 29) ?lit] =>
                    destruct (@eq_vec 3 (@subrange_vec_dec 32 raw 31 29) lit)
                end;
                repeat rewrite Bool.andb_false_r; repeat rewrite Bool.andb_false_l;
                try reflexivity;
                lazymatch goal with
                | |- (if ?selector then _ else _) = _ => destruct selector; reflexivity
                end ]);
        clear Hfunct;
        rewrite Hreject at 1; clear Hreject;
        etransitivity; [apply MulEquiv_DecodeFull.step_none_left|]
      end
  end.

Local Ltac fp_memory_skip_disabled_suffix opcode :=
  repeat first [fp_load_peel_false opcode | fp_memory_skip_vector_candidate opcode |
    lazymatch goal with
    | |- ST.Defs.bind
          (ST.Defs.and_boolM (Sail.currentlyEnabled ?ext) (ST.returnM ?test)) ?k = _ =>
        let H := fp_memory_reject_guard opcode ext test k in
        refine (eq_trans H _)
    | |- ST.Defs.bind (ST.Defs.bind
          (ST.Defs.and_boolM (Sail.currentlyEnabled ?ext) (ST.returnM ?test)) ?k) ?outer = _ =>
        let H := fp_memory_reject_guard opcode ext test k in
        refine (eq_trans (f_equal (fun value => ST.Defs.bind value outer) H) _)
    | |- ST.Defs.bind (Sail.currentlyEnabled ?ext) ?k = _ =>
        let H := constr:(fp_memory_skip_pure_bind (Sail.currentlyEnabled ext) _ k
          ltac:(reflexivity)) in
        refine (eq_trans H _)
    | |- ST.Defs.bind (ST.returnM None)
         (fun w => match w with Some v => ?yes | None => ?no end) = _ =>
        etransitivity; [apply MulEquiv_DecodeFull.step_none_left |]
    end | progress cbn beta iota zeta ].

Local Lemma fp_load_disabled_decode_shape raw fmt
    (Hopcode : bv_extract 0 7 raw = Z_to_bv 7 0x07)
    (Hwidth : bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt) :
  let ins := scalar_sail_fp_load fmt (bv_extract 20 12 raw) (bv_extract 15 5 raw) (bv_extract 7 5 raw) in
  exists next : option ST.instruction -> ST.M ST.instruction,
    Sail.ext_decode raw =
      ST.Defs.bind
        (ST.Defs.bind (Sail.float_load_store_width_supported (scalar_fp_mem_width fmt))
          (fun enabled => ST.returnM (if enabled then Some ins else None))) next /\
    next None = ST.returnM (ST.ILLEGAL raw).
Proof.
  cbn beta zeta. eexists; split; [|shelve].
  destruct (ScalarAccessFpLoadDecode.fp_load_slices raw fmt Hwidth) as (Htop & Hlow).
  rewrite (proj2_sig (ScalarAccessFpLoadDecode.fp_load_decoder_prefix raw Hopcode)).
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta [ScalarAccessFpLoadDecode.fp_load_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?candidate else ?other) ?next = _ =>
      let H := fresh "Hmatch" in
      assert (H : test = true) by
        (rewrite MulEquiv_DecodeFull.reg_decoding_matches, (sail_low7 32), Hopcode, Htop, Hlow;
         destruct fmt; reflexivity);
      refine (eq_trans (ScalarAccessFpLoadDecode.fp_load_select_candidate test candidate other next H) _);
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
  Unshelve. cbn beta iota zeta.
  fp_memory_skip_disabled_suffix Hopcode.
  reflexivity.
Qed.

Theorem scalar_sail_decode_fp_load_disabled_from_width_guard {S} (handle : effect_handler_on S)
    s raw fmt width_trace :
  bv_extract 0 7 raw = Z_to_bv 7 0x07 ->
  bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
  sail_run handle (Sail.float_load_store_width_supported (scalar_fp_mem_width fmt))
    s false s width_trace ->
  exists trace,
    sail_run handle (Sail.ext_decode raw) s (ST.ILLEGAL raw) s trace.
Proof.
  intros Hopcode Hwidth Hguard.
  destruct (fp_load_disabled_decode_shape raw fmt Hopcode Hwidth) as (next & Heq & Hsuccess).
  rewrite Heq. eexists. eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hguard|constructor].
  - rewrite Hsuccess. constructor.
Qed.

Local Lemma fp_store_disabled_decode_shape raw fmt
    (Hopcode : bv_extract 0 7 raw = Z_to_bv 7 0x27)
    (Hwidth : bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt) :
  let ins := scalar_sail_fp_store fmt (bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw))
        (bv_extract 15 5 raw) (bv_extract 20 5 raw) in
  exists next : option ST.instruction -> ST.M ST.instruction,
    Sail.ext_decode raw =
      ST.Defs.bind
        (ST.Defs.bind (Sail.float_load_store_width_supported (scalar_fp_mem_width fmt))
          (fun enabled => ST.returnM (if enabled then Some ins else None))) next /\
    next None = ST.returnM (ST.ILLEGAL raw).
Proof.
  cbn beta zeta. eexists; split; [|shelve].
  destruct (ScalarAccessFpLoadDecode.fp_load_slices raw fmt Hwidth) as (Htop & Hlow).
  rewrite (proj2_sig (ScalarAccessFpLoadDecode.fp_store_decoder_prefix raw Hopcode)).
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta [ScalarAccessFpLoadDecode.fp_store_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?candidate else ?other) ?next = _ =>
      let H := fresh "Hmatch" in
      assert (H : test = true) by
        (rewrite MulEquiv_DecodeFull.reg_decoding_matches, (sail_low7 32), Hopcode, Htop, Hlow;
         destruct fmt; reflexivity);
      refine (eq_trans (ScalarAccessFpLoadDecode.fp_load_select_candidate test candidate other next H) _);
      clear H; cbn beta iota zeta
  end.
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = ST.Defs.bind ?wanted _ =>
      let H := fresh "Hbranch" in
      assert (H : body = wanted) by
        (rewrite Hlow, sail_slice_rs1, sail_slice_rd, sail_slice_rs2, ScalarAccessFpLoadDecode.fp_store_slice_imm_hi,
           MulEquiv_DecodeFull.reg_decoding_id; destruct fmt; reflexivity);
      rewrite H at 1; clear H; reflexivity
  end.
  Unshelve. cbn beta iota zeta.
  fp_memory_skip_disabled_suffix Hopcode.
  reflexivity.
Qed.

Theorem scalar_sail_decode_fp_store_disabled_from_width_guard {S} (handle : effect_handler_on S)
    s raw fmt width_trace :
  bv_extract 0 7 raw = Z_to_bv 7 0x27 ->
  bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
  sail_run handle (Sail.float_load_store_width_supported (scalar_fp_mem_width fmt))
    s false s width_trace ->
  exists trace,
    sail_run handle (Sail.ext_decode raw) s (ST.ILLEGAL raw) s trace.
Proof.
  intros Hopcode Hwidth Hguard.
  destruct (fp_store_disabled_decode_shape raw fmt Hopcode Hwidth) as (next & Heq & Hsuccess).
  rewrite Heq. eexists. eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hguard|constructor].
  - rewrite Hsuccess. constructor.
Qed.

Local Lemma fp_narrow_slices raw (half : bool) :
  bv_extract 12 3 raw = Z_to_bv 3 (if half then 1 else 0) ->
  @subrange_vec_dec 32 raw 14 14 = ('b"0") /\
  @subrange_vec_dec 32 raw 13 12 = Z_to_bv 2 (if half then 1 else 0).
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
  rewrite Hwidth. destruct half; split; reflexivity.
Qed.

Theorem scalar_sail_decode_fp_load_narrow raw (half : bool)
    (Hopcode : bv_extract 0 7 raw = Z_to_bv 7 0x07)
    (Hwidth : bv_extract 12 3 raw = Z_to_bv 3 (if half then 1 else 0)) :
  Sail.ext_decode raw = ST.returnM (ST.ILLEGAL raw).
Proof.
  destruct (fp_narrow_slices raw half Hwidth) as (Htop & Hlow).
  rewrite (proj2_sig (ScalarAccessFpLoadDecode.fp_load_decoder_prefix raw Hopcode)).
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta [ScalarAccessFpLoadDecode.fp_load_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?candidate else ?other) ?next = _ =>
      let H := fresh "Hmatch" in
      assert (H : test = true) by
        (rewrite MulEquiv_DecodeFull.reg_decoding_matches, (sail_low7 32), Hopcode, Htop, Hlow;
         destruct half; reflexivity);
      refine (eq_trans (ScalarAccessFpLoadDecode.fp_load_select_candidate test candidate other next H) _);
      clear H; cbn beta iota zeta
  end.
  lazymatch goal with
  | |- ST.Defs.bind ?body ?next = _ =>
      let H := fresh "Hbranch" in
      assert (H : body = ST.returnM None) by
        (rewrite Hlow, MulEquiv_DecodeFull.reg_decoding_id; destruct half; reflexivity);
      rewrite H at 1; clear H;
      etransitivity; [apply MulEquiv_DecodeFull.step_none_left|]
  end.
  cbn beta iota zeta.
  fp_memory_skip_disabled_suffix Hopcode.
  reflexivity.
Qed.

Theorem scalar_sail_decode_fp_store_narrow raw (half : bool)
    (Hopcode : bv_extract 0 7 raw = Z_to_bv 7 0x27)
    (Hwidth : bv_extract 12 3 raw = Z_to_bv 3 (if half then 1 else 0)) :
  Sail.ext_decode raw = ST.returnM (ST.ILLEGAL raw).
Proof.
  destruct (fp_narrow_slices raw half Hwidth) as (Htop & Hlow).
  rewrite (proj2_sig (ScalarAccessFpLoadDecode.fp_store_decoder_prefix raw Hopcode)).
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta [ScalarAccessFpLoadDecode.fp_store_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?candidate else ?other) ?next = _ =>
      let H := fresh "Hmatch" in
      assert (H : test = true) by
        (rewrite MulEquiv_DecodeFull.reg_decoding_matches, (sail_low7 32), Hopcode, Htop, Hlow;
         destruct half; reflexivity);
      refine (eq_trans (ScalarAccessFpLoadDecode.fp_load_select_candidate test candidate other next H) _);
      clear H; cbn beta iota zeta
  end.
  lazymatch goal with
  | |- ST.Defs.bind ?body ?next = _ =>
      let H := fresh "Hbranch" in
      assert (H : body = ST.returnM None) by
        (rewrite Hlow, MulEquiv_DecodeFull.reg_decoding_id; destruct half; reflexivity);
      rewrite H at 1; clear H;
      etransitivity; [apply MulEquiv_DecodeFull.step_none_left|]
  end.
  cbn beta iota zeta.
  fp_memory_skip_disabled_suffix Hopcode.
  reflexivity.
Qed.

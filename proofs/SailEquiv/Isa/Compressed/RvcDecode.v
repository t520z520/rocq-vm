From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge PCBridge
  SailWordOps Bitfield DecodedBaseALU DecodeEquiv_OpImm JumpAlignment RamReadAdapter.

Import ListNotations.
Existing Instance ST.Decidable_eq_regidx.
Open Scope Z_scope.
Local Set Printing Depth 8.

(* ------------------------------------------------------------------ *)
(* Structural views of a 16-bit compressed instruction.                *)
(* ------------------------------------------------------------------ *)

(* A C.ADDI / C.NOP encoding has quadrant 01, funct3 000, and the six-bit
   immediate split as bit 12 || bits 6:2.  The register field occupies
   bits 11:7.  Keeping these as explicit extraction facts lets the same
   lemma serve both the zero-register C.NOP case and general C.ADDI. *)
Record rvc_ci_fields (h : word16) (imm : bv 6) (rd : reg_id) : Prop := {
  rvc_ci_low2 : bv_extract 0 2 h = Z_to_bv 2 1;
  rvc_ci_funct3 : bv_extract 13 3 h = Z_to_bv 3 0;
  rvc_ci_rd : bv_extract 7 5 h = rd;
  rvc_ci_imm : bv_concat 6 (bv_extract 12 1 h) (bv_extract 2 5 h) = imm
}.

(* The six-bit immediate used by the handwritten decoder. *)
Definition rvc_imm6 (h : word16) : bv 6 :=
  bv_concat 6 (bv_extract 12 1 h) (bv_extract 2 5 h).

Lemma rvc_ci_fields_intro h rd :
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 0 ->
  bv_extract 7 5 h = rd ->
  rvc_ci_fields h (rvc_imm6 h) rd.
Proof.
  intros. constructor; auto.
Qed.

(* ------------------------------------------------------------------ *)
(* The handwritten decoder.                                            *)
(* ------------------------------------------------------------------ *)

(* C.ADDI and C.NOP both map to an architectural ADD of the six-bit signed
   immediate.  For C.NOP the destination is x0, so the write is discarded. *)
Lemma vm_decode_c_ci h imm rd :
  rvc_ci_fields h imm rd ->
  decode16 h = Some (I_OpImm AluADD rd rd (sext64 imm)).
Proof.
  intros [Hq Hf Hrd Him].
  unfold decode16.
  rewrite Hq, Hf, Hrd, Him.
  change (bv_unsigned (Z_to_bv 2 1)) with 1.
  change (bv_unsigned (Z_to_bv 3 0)) with 0.
  reflexivity.
Qed.

Corollary vm_decode_c_addi h rd :
  rvc_ci_fields h (rvc_imm6 h) rd ->
  decode16 h = Some (I_OpImm AluADD rd rd (sext64 (rvc_imm6 h))).
Proof. apply vm_decode_c_ci. Qed.

(* The exact C.NOP case: rd = x0. *)
Corollary vm_decode_c_nop h :
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 0 ->
  bv_extract 7 5 h = rvc_x0 ->
  decode16 h = Some (I_OpImm AluADD rvc_x0 rvc_x0 (sext64 (rvc_imm6 h))).
Proof. intros. apply vm_decode_c_ci. now apply rvc_ci_fields_intro. Qed.

(* ------------------------------------------------------------------ *)
(* Sail's compressed decoder.                                          *)
(* ------------------------------------------------------------------ *)

Local Definition zreg : ST.regidx := ST.Regidx rvc_x0.

Local Lemma sail_zreg_eq : Sail.zreg = zreg.
Proof. vm_compute. reflexivity. Qed.

Local Lemma regidx_neq_zero rd (H : ST.Regidx rd <> zreg) :
  negb (bool_decide (ST.Regidx rd = Sail.zreg)) = true.
Proof.
  apply negb_true_iff, bool_decide_false. intro Heq.
  apply H. now rewrite <- sail_zreg_eq.
Qed.

Local Lemma reg_decoding_matches (r : reg_id) :
  Sail.encdec_reg_backwards_matches r = true.
Proof. reflexivity. Qed.

Local Lemma reg_decoding_id (r : reg_id) :
  Sail.encdec_reg_backwards r = ST.returnM (ST.Regidx r).
Proof.
  change (Sail.encdec_reg_backwards r = ST.returnM (ST.Regidx r)).
  unfold Sail.encdec_reg_backwards. cbn [Sail.base_E_enabled].
  change (ST.returnM (ST.Regidx (TypeCasts.autocast (T := Values.mword)
    (@subrange_vec_dec 5 r 4 0))) = ST.returnM (ST.Regidx r)).
  now rewrite TypeCasts.autocast_refl, (sail_low5 5), extract_all.
Qed.

Local Lemma bind_return {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.

Local Ltac reduce_return := rewrite bind_return at 1; cbn beta iota zeta.

(* Reduce one leading decoder guard whose test is fully determined by the
   structural fields.  This mirrors the pattern used for the 32-bit
   decoder in DecodeEquiv_OpImm. *)
Local Ltac reduce_first_if flag solve_guard :=
  match goal with
  | |- ?bind ?m ?k = ?rhs =>
    match m with
    | (if ?test then _ else _) =>
        let Htest := fresh in
        assert (Htest : test = flag) by solve_guard;
        rewrite Htest; clear Htest; cbn beta iota zeta
    end
  end.

(* Slice views used by the generated compressed decoder. *)
Local Ltac solve_half_slice :=
  unfold subrange_vec_dec;
  rewrite autocast_refl;
  unfold to_word_idx;
  rewrite MachineWord.cast_idx_refl;
  reflexivity.

Lemma sail_half_low2 (h : word16) :
  @subrange_vec_dec 16 h 1 0 = bv_extract 0 2 h.
Proof. solve_half_slice. Qed.

Lemma sail_half_funct3 (h : word16) :
  @subrange_vec_dec 16 h 15 13 = bv_extract 13 3 h.
Proof. solve_half_slice. Qed.

Lemma sail_half_rd (h : word16) :
  @subrange_vec_dec 16 h 11 7 = bv_extract 7 5 h.
Proof. solve_half_slice. Qed.

Lemma sail_half_imm_bit (h : word16) :
  @subrange_vec_dec 16 h 12 12 = bv_extract 12 1 h.
Proof. solve_half_slice. Qed.

Lemma sail_half_imm_low (h : word16) :
  @subrange_vec_dec 16 h 6 2 = bv_extract 2 5 h.
Proof. solve_half_slice. Qed.

Local Lemma regid_neq_zero rd (H : ST.Regidx rd <> zreg) : rd <> rvc_x0.
Proof. intro Hr. apply H. now subst. Qed.

Local Lemma low2_eq_00_false h (Hq : bv_extract 0 2 h = Z_to_bv 2 1) :
  eq_vec (@subrange_vec_dec 16 h 1 0) (('b"00") : mword 2) = false.
Proof.
  assert (Hsub : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 1)
    by (rewrite sail_half_low2; exact Hq).
  apply eq_vec_false_iff. intro He.
  apply (f_equal bv_unsigned) in He. rewrite Hsub in He.
  vm_compute in He. discriminate He.
Qed.

Local Lemma low2_eq_10_false h (Hq : bv_extract 0 2 h = Z_to_bv 2 1) :
  eq_vec (@subrange_vec_dec 16 h 1 0) (('b"10") : mword 2) = false.
Proof.
  assert (Hsub : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 1)
    by (rewrite sail_half_low2; exact Hq).
  apply eq_vec_false_iff. intro He.
  apply (f_equal bv_unsigned) in He. rewrite Hsub in He.
  vm_compute in He. discriminate He.
Qed.

Local Lemma c_nop_guard_false h rd
    (Hq : bv_extract 0 2 h = Z_to_bv 2 1)
    (Hf3 : bv_extract 13 3 h = Z_to_bv 3 0)
    (Hrdv : bv_extract 7 5 h = rd)
    (Hrd : rd <> rvc_x0) :
  (eq_vec (@subrange_vec_dec 16 h 15 13) (('b"000") : mword 3) &&
   (eq_vec (@subrange_vec_dec 16 h 11 7) (('b"00000") : mword 5) &&
    eq_vec (@subrange_vec_dec 16 h 1 0) (('b"01") : mword 2))) = false.
Proof.
  assert (Hf3s : @subrange_vec_dec 16 h 15 13 = Z_to_bv 3 0)
    by (rewrite sail_half_funct3; exact Hf3).
  assert (Hrds : @subrange_vec_dec 16 h 11 7 = rd)
    by (rewrite sail_half_rd; exact Hrdv).
  assert (Hqs : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 1)
    by (rewrite sail_half_low2; exact Hq).
  rewrite Hf3s, Hrds, Hqs.
  assert (Hmid : @eq_vec 5 rd (('b"00000") : mword 5) = false) by
    (apply eq_vec_false_iff; intro He; apply Hrd; now rewrite He).
  change ((@eq_vec 3 (Z_to_bv 3 0) (('b"000") : mword 3)) &&
          (@eq_vec 5 rd (('b"00000") : mword 5) &&
           @eq_vec 2 (Z_to_bv 2 1) (('b"01") : mword 2)) = false).
  rewrite Hmid. cbn. reflexivity.
Qed.

Local Lemma c_nop_guard_true h
    (Hq : bv_extract 0 2 h = Z_to_bv 2 1)
    (Hf3 : bv_extract 13 3 h = Z_to_bv 3 0)
    (Hrdv : bv_extract 7 5 h = rvc_x0) :
  (eq_vec (@subrange_vec_dec 16 h 15 13) (('b"000") : mword 3) &&
   (eq_vec (@subrange_vec_dec 16 h 11 7) (('b"00000") : mword 5) &&
    eq_vec (@subrange_vec_dec 16 h 1 0) (('b"01") : mword 2))) = true.
Proof.
  assert (Hf3s : @subrange_vec_dec 16 h 15 13 = Z_to_bv 3 0)
    by (rewrite sail_half_funct3; exact Hf3).
  assert (Hrds : @subrange_vec_dec 16 h 11 7 = Z_to_bv 5 0).
  { rewrite sail_half_rd. transitivity rvc_x0; [exact Hrdv | reflexivity]. }
  assert (Hqs : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 1)
    by (rewrite sail_half_low2; exact Hq).
  rewrite Hf3s, Hrds, Hqs. reflexivity.
Qed.

Local Lemma c_addi_guard_true h
    (Hq : bv_extract 0 2 h = Z_to_bv 2 1)
    (Hf3 : bv_extract 13 3 h = Z_to_bv 3 0) :
  (Sail.encdec_reg_backwards_matches (@subrange_vec_dec 16 h 11 7) &&
   (eq_vec (@subrange_vec_dec 16 h 15 13) (('b"000") : mword 3) &&
    eq_vec (@subrange_vec_dec 16 h 1 0) (('b"01") : mword 2))) = true.
Proof.
  assert (Hf3s : @subrange_vec_dec 16 h 15 13 = Z_to_bv 3 0)
    by (rewrite sail_half_funct3; exact Hf3).
  assert (Hqs : @subrange_vec_dec 16 h 1 0 = Z_to_bv 2 1)
    by (rewrite sail_half_low2; exact Hq).
  rewrite reg_decoding_matches, Hf3s, Hqs.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Run-level shape lemmas for the Zca checks inside the decoder.       *)
(* ------------------------------------------------------------------ *)

(* The C.NOP guard is [and_boolM (currentlyEnabled Zca) (returnM b)].
   The Zca check is effectful (it reads misa), so only a run is available. *)
Lemma sail_run_and_boolM_zca_left fallback s b :
  sail_misa_c_enabled s ->
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Zca) (ST.returnM b))
    s b s tr.
Proof.
  intro Hc.
  destruct (sail_zca_check_runs fallback s Hc) as [tr Hz].
  exists (tr ++ []).
  unfold ST.Defs.and_boolM.
  eapply sail_run_bind; [exact Hz |].
  cbn beta iota zeta. apply SailRunRet.
Qed.

(* The C.ADDI body is [and_boolM (returnM true) (currentlyEnabled Zca)]. *)
Lemma sail_run_and_boolM_zca_right fallback s :
  sail_misa_c_enabled s ->
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.and_boolM (ST.returnM true) (Sail.currentlyEnabled ST.Ext_Zca))
    s true s tr.
Proof.
  intro Hc.
  destruct (sail_zca_check_runs fallback s Hc) as [tr Hz].
  exists ([] ++ tr).
  unfold ST.Defs.and_boolM.
  eapply sail_run_bind; [apply SailRunRet |].
  cbn beta iota zeta. exact Hz.
Qed.

Local Ltac run_return :=
  eapply sail_run_bind; [apply SailRunRet | cbn beta iota zeta].

(* C.NOP is the shallower of the two RVC decode paths: one Zca check in
   the guard, then a pure return. *)
Theorem sail_decode_c_nop_runs fallback s h imm :
  sail_misa_c_enabled s ->
  rvc_ci_fields h imm rvc_x0 ->
  exists tr, sail_run (with_registers fallback)
    (Sail.ext_decode_compressed h) s (ST.C_NOP imm) s tr.
Proof.
  intros Hc [Hq Hf3 Hrdv Him].
  destruct (sail_run_and_boolM_zca_left fallback s true Hc) as [tz Hz].
  unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  cbn beta zeta.
  eexists.
  rewrite (low2_eq_10_false h Hq), !Bool.andb_false_r.
  cbn beta iota zeta.
  run_return.
  rewrite (c_nop_guard_true h Hq Hf3 Hrdv).
  eapply sail_run_bind; [exact Hz |].
  cbn beta iota zeta.
  repeat run_return.
  rewrite sail_half_imm_bit, sail_half_imm_low.
  replace (@concat_vec 1 5 (bv_extract 12 1 h) (bv_extract 2 5 h))
    with (bv_concat 6 (bv_extract 12 1 h) (bv_extract 2 5 h)) by reflexivity.
  rewrite Him.
  apply SailRunRet.
Qed.

(* C.ADDI has two Zca checks: the C.NOP guard (false) and the body's
   nonzero-register gate (true).  Both runs are prepared before the
   existential trace is chosen, so the resulting trace can mention them. *)
Theorem sail_decode_c_addi_runs fallback s h imm rd :
  sail_misa_c_enabled s ->
  rvc_ci_fields h imm rd ->
  ST.Regidx rd <> ST.Regidx rvc_x0 ->
  exists tr, sail_run (with_registers fallback)
    (Sail.ext_decode_compressed h) s (ST.C_ADDI (imm, ST.Regidx rd)) s tr.
Proof.
  intros Hc [Hq Hf3 Hrdv Him] Hrd.
  destruct (sail_run_and_boolM_zca_left fallback s false Hc) as [t1 H1].
  destruct (sail_run_and_boolM_zca_right fallback s Hc) as [t2 H2].
  unfold Sail.ext_decode_compressed, Sail.encdec_compressed_backwards.
  cbn beta zeta.
  eexists.
  rewrite (low2_eq_10_false h Hq), !Bool.andb_false_r.
  cbn beta iota zeta.
  run_return.
  rewrite (c_nop_guard_false h rd Hq Hf3 Hrdv (regid_neq_zero rd Hrd)).
  eapply sail_run_bind; [exact H1 |].
  cbn beta iota zeta.
  rewrite !(low2_eq_00_false h Hq), !Bool.andb_false_r.
  cbn beta iota zeta.
  repeat run_return.
  rewrite (c_addi_guard_true h Hq Hf3). cbn beta iota zeta.
  rewrite sail_half_rd, Hrdv.
  (* Outer bind introduced by the option unwrapping. *)
  eapply sail_run_bind.
  - cbn beta iota zeta.
    rewrite reg_decoding_id.
    eapply (sail_run_bind (with_registers fallback) (ST.returnM (ST.Regidx rd))).
    + apply SailRunRet.
    + cbn beta iota zeta.
      unfold Instances.generic_neq, Instances.generic_eq.
      rewrite (regidx_neq_zero rd Hrd).
      cbn beta iota zeta.
      eapply (sail_run_bind (with_registers fallback)
        (ST.Defs.and_boolM (ST.returnM true) (Sail.currentlyEnabled ST.Ext_Zca))).
      * exact H2.
      * cbn beta iota zeta.
        repeat run_return.
        rewrite sail_half_imm_bit, sail_half_imm_low.
        replace (@concat_vec 1 5 (bv_extract 12 1 h) (bv_extract 2 5 h))
          with (bv_concat 6 (bv_extract 12 1 h) (bv_extract 2 5 h)) by reflexivity.
        rewrite Him.
        apply SailRunRet.
  - cbn beta iota zeta.
    repeat run_return.
    apply SailRunRet.
Qed.

(* ------------------------------------------------------------------ *)
(* Execution of the decoded forms.                                     *)
(* ------------------------------------------------------------------ *)

Lemma sail_execute_c_addi imm rd :
  Sail.execute (ST.C_ADDI (imm, ST.Regidx rd)) =
    ST.returnM (ST.ExecuteAs (ST.ITYPE
      (Sail.sign_extend' 12 imm, ST.Regidx rd, ST.Regidx rd, ST.ADDI))).
Proof. reflexivity. Qed.

Lemma sail_execute_c_nop imm :
  Sail.execute (ST.C_NOP imm) = ST.returnM Sail.RETIRE_SUCCESS.
Proof. reflexivity. Qed.

(* The actual execution path: Sail's C_ADDI wrapper returns ExecuteAs of
   the architectural ITYPE, which the active-step code then executes.  This
   composes that second call with the proved base-ALU body. *)
Lemma sail_execute_c_addi_body fallback h s imm rd :
  R_xregs h s ->
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.execute (ST.C_ADDI (imm, ST.Regidx rd)))
      (fun r => match r with
                | ST.ExecuteAs ins => Sail.execute ins
                | _ => ST.returnM r
                end))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite s rd
      (base_alu_value (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd) h)) tr.
Proof.
  intro HR.
  rewrite sail_execute_c_addi.
  cbn beta iota zeta.
  exact (execute_base_alu_body fallback
    (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd) h s rd HR).
Qed.

Lemma sail_execute_c_nop_body fallback s imm :
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (ST.C_NOP imm)) s Sail.RETIRE_SUCCESS s tr.
Proof.
  rewrite sail_execute_c_nop.
  eexists. constructor.
Qed.

(* Run-level combined symbolic C.ADDI result.  The Zca check is an
   effectful misa read, so the decoder result is a [sail_run], not a pure
   equality.  The actual two-stage execution body is proved separately. *)
Theorem sail_c_addi_decode_execute_runs fallback s h imm rd hs :
  sail_misa_c_enabled s ->
  rvc_ci_fields h imm rd ->
  ST.Regidx rd <> ST.Regidx rvc_x0 ->
  R_xregs hs s ->
  decode16 h = Some (I_OpImm AluADD rd rd (sext64 imm)) /\
  (exists trd, sail_run (with_registers fallback)
    (Sail.ext_decode_compressed h) s (ST.C_ADDI (imm, ST.Regidx rd)) s trd) /\
  (exists tre, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.execute (ST.C_ADDI (imm, ST.Regidx rd)))
      (fun r => match r with
                | ST.ExecuteAs ins => Sail.execute ins
                | _ => ST.returnM r
                end))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite s rd
      (base_alu_value (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd) hs)) tre).
Proof.
  intros Hc Hf Hrd Hx.
  split; [now apply vm_decode_c_ci | split].
  - now apply sail_decode_c_addi_runs.
  - now apply sail_execute_c_addi_body.
Qed.

Theorem sail_c_nop_decode_execute_runs fallback s h imm :
  sail_misa_c_enabled s ->
  rvc_ci_fields h imm rvc_x0 ->
  decode16 h = Some (I_OpImm AluADD rvc_x0 rvc_x0 (sext64 imm)) /\
  (exists trd, sail_run (with_registers fallback)
    (Sail.ext_decode_compressed h) s (ST.C_NOP imm) s trd) /\
  (exists tre, sail_run (with_registers fallback)
    (Sail.execute (ST.C_NOP imm)) s Sail.RETIRE_SUCCESS s tre).
Proof.
  intros Hc Hf.
  split; [now apply vm_decode_c_ci | split].
  - now apply sail_decode_c_nop_runs.
  - now apply sail_execute_c_nop_body.
Qed.

(* A single run from the actual decoder into the actual execution body.
   The decoder's Zca read is effectful, so the decode and execution are
   composed with [sail_run_bind], not by equating the check to a pure
   return. *)
Theorem sail_c_addi_decode_execute_body_runs fallback s h imm rd hs :
  sail_misa_c_enabled s ->
  rvc_ci_fields h imm rd ->
  ST.Regidx rd <> ST.Regidx rvc_x0 ->
  R_xregs hs s ->
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.ext_decode_compressed h)
      (fun ins => match ins with
        | ST.C_ADDI (imm', rsd) =>
            ST.Defs.bind (Sail.execute (ST.C_ADDI (imm', rsd)))
              (fun r => match r with
                        | ST.ExecuteAs x => Sail.execute x
                        | _ => ST.returnM r
                        end)
        | _ => ST.returnM Sail.RETIRE_SUCCESS
        end))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite s rd
      (base_alu_value (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd) hs)) tr.
Proof.
  intros Hc Hf Hrd Hx.
  destruct (sail_decode_c_addi_runs fallback s h imm rd Hc Hf Hrd) as [td Hd].
  destruct (sail_execute_c_addi_body fallback hs s imm rd Hx) as [te He].
  exists (td ++ te).
  eapply sail_run_bind; [exact Hd |].
  cbn beta iota zeta.
  exact He.
Qed.

Theorem sail_c_nop_decode_execute_body_runs fallback s h imm :
  sail_misa_c_enabled s ->
  rvc_ci_fields h imm rvc_x0 ->
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.ext_decode_compressed h)
      (fun ins => match ins with
        | ST.C_NOP imm' => Sail.execute (ST.C_NOP imm')
        | _ => ST.returnM Sail.RETIRE_SUCCESS
        end))
    s Sail.RETIRE_SUCCESS s tr.
Proof.
  intros Hc Hf.
  destruct (sail_decode_c_nop_runs fallback s h imm Hc Hf) as [td Hd].
  destruct (sail_execute_c_nop_body fallback s imm) as [te He].
  exists (td ++ te).
  eapply sail_run_bind; [exact Hd |].
  cbn beta iota zeta.
  exact He.
Qed.

(* The architectural ITYPE body produced by C.ADDI agrees with the
   handwritten instruction selected by [decode16]. *)
Lemma c_addi_arch_body imm rd :
  ST.ITYPE (@Sail.sign_extend' 6 12 imm, ST.Regidx rd, ST.Regidx rd, ST.ADDI)
    = sail_base_alu (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd) rd.
Proof. reflexivity. Qed.

(** * Raw RV64F/D moves between integer and floating-point registers *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailWordOps Bitfield HartStateEquiv
  MachineRegisterEquiv XRegBridge IrqEquivTimerProfile FloatEquiv_Freg FloatEquiv_Dirty
  ScalarAccessFpBinaryState ScalarAccessFpCompareState ScalarAccessFpClassState.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_fp_move_to_x_sail_instr fmt (rd : reg_id) (rs1 : freg_id) : ST.instruction :=
  match fmt with
  | Fp32 => ST.F_UN_TYPE_X_S (ST.Fregidx rs1, ST.Regidx rd, ST.FMV_X_W)
  | Fp64 => ST.F_UN_X_TYPE_D (ST.Fregidx rs1, ST.Regidx rd, ST.FMV_X_D)
  end.

Definition scalar_fp_move_from_x_sail_instr fmt (rd : freg_id) (rs1 : reg_id) : ST.instruction :=
  match fmt with
  | Fp32 => ST.F_UN_TYPE_F_S (ST.Regidx rs1, ST.Fregidx rd, ST.FMV_W_X)
  | Fp64 => ST.F_UN_F_TYPE_D (ST.Regidx rs1, ST.Fregidx rd, ST.FMV_D_X)
  end.

Definition scalar_fp_move_to_x_value fmt (value : word64) : word64 :=
  match fmt with Fp32 => sext64 (bv_extract 0 32 value) | Fp64 => value end.

Definition scalar_fp_move_from_x_value fmt (value : word64) : word64 :=
  match fmt with Fp32 => box_f32 (bv_extract 0 32 value) | Fp64 => value end.

Local Lemma scalar_fp_move_sext_word (v : word32) :
  @Sail.sign_extend' 32 64 v = sext64 v.
Proof. reflexivity. Qed.

Local Lemma scalar_fp_move_sext_full (v : word64) :
  @Sail.sign_extend' 64 64 v = v.
Proof.
  unfold Sail.sign_extend', SailStdpp.Operators_mwords.sign_extend,
    SailStdpp.Operators_mwords.exts_vec, MachineWord.sign_extend.
  apply bv_sign_extend_idemp.
Qed.

Local Lemma scalar_fp_move_extract_full (v : word64) :
  @subrange_vec_dec 64 v 63 0 = v.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx, MachineWord.slice. rewrite MachineWord.cast_idx_refl.
  apply bv_eq. rewrite bv_extract_0_unsigned. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma scalar_sail_nan_box64 (v : word64) : @Sail.nan_box 64 64 v = v.
Proof.
  unfold Sail.nan_box, Sail.__id.
  replace (64 - 64) with 0 by reflexivity. rewrite autocast_refl.
  change (bv_concat 64 (Sail.ones 0) v = v).
  apply bv_eq. rewrite (concat_unsigned_add 0 64).
  change (0 * 2 ^ 64 + bv_unsigned v = bv_unsigned v).
  reflexivity.
Qed.

Local Lemma scalar_fp_move_to_x_runs fallback s fmt rd rs1 :
  let value := scalar_fp_move_to_x_value fmt (sail_fread s rs1) in
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (scalar_fp_move_to_x_sail_instr fmt rd rs1))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd value) tr.
Proof.
  intros value.
  destruct (fp_rF_bits_runs fallback s rs1) as (tr & Hread).
  destruct (sail_wX_bits_runs fallback s rd value) as (tw & Hwrite).
  destruct fmt.
  - eexists. cbn [scalar_fp_move_to_x_sail_instr Sail.execute Sail.execute_F_UN_TYPE_X_S].
    eapply sail_run_bind; [exact Hread|].
    cbn beta. rewrite (sail_low32 64), scalar_fp_move_sext_word.
    eapply fp_sail_run_bind0; [exact Hwrite|constructor].
  - eexists. cbn [scalar_fp_move_to_x_sail_instr Sail.execute Sail.execute_F_UN_X_TYPE_D].
    eapply sail_run_bind; [apply assert_true_run|]. cbn beta.
    eapply sail_run_bind; [exact Hread|].
    cbn beta. rewrite scalar_fp_move_extract_full, scalar_fp_move_sext_full.
    eapply fp_sail_run_bind0; [exact Hwrite|constructor].
Qed.

Local Lemma scalar_fp_move_from_x_runs fallback s fmt rd rs1 :
  let value := scalar_fp_move_from_x_value fmt (sail_xread s rs1) in
  Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (scalar_fp_move_from_x_sail_instr fmt rd rs1))
    s Sail.RETIRE_SUCCESS (fp_dirty_fd (fp_write_freg s rd value)) tr.
Proof.
  intros value Hvirt.
  destruct (sail_rX_bits_runs fallback s rs1) as (tr & Hread).
  destruct (fp_wF_bits_runs fallback s rd value Hvirt) as (tw & Hwrite).
  destruct fmt.
  - eexists. cbn [scalar_fp_move_from_x_sail_instr Sail.execute Sail.execute_F_UN_TYPE_F_S].
    eapply sail_run_bind; [exact Hread|].
    cbn beta. rewrite (sail_low32 64), sail_nan_box32.
    eapply fp_sail_run_bind0; [exact Hwrite|constructor].
  - eexists. cbn [scalar_fp_move_from_x_sail_instr Sail.execute Sail.execute_F_UN_F_TYPE_D].
    eapply sail_run_bind; [apply assert_true_run|]. cbn beta.
    eapply sail_run_bind; [exact Hread|].
    cbn beta. rewrite scalar_fp_move_extract_full, scalar_sail_nan_box64.
    eapply fp_sail_run_bind0; [exact Hwrite|constructor].
Qed.

Theorem sail_scalar_fp_move_to_x_body_agrees fallback h s fmt rd rs1 :
  R_hart h s ->
  exists value trace,
    @eval_fp_to_int_instr SailFloatOps h (I_FMvFToX fmt rd rs1) = Some (fflag_NONE, value) /\
    sail_run (with_registers fallback) (Sail.execute (scalar_fp_move_to_x_sail_instr fmt rd rs1))
      s Sail.RETIRE_SUCCESS (scalar_fp_compare_sail_body s rd value fflag_NONE) trace /\
    R_hart (scalar_fp_compare_source_body h rd value fflag_NONE)
      (scalar_fp_compare_sail_body s rd value fflag_NONE).
Proof.
  intros Hrel.
  destruct (scalar_fp_move_to_x_runs fallback s fmt rd rs1) as (tr & Hrun).
  exists (scalar_fp_move_to_x_value fmt (sail_fread s rs1)), tr. split.
  - destruct fmt; cbn [eval_fp_to_int_instr scalar_fp_move_to_x_value];
      unfold read_freg; now rewrite (R_hart_fregs _ _ Hrel rs1).
  - split.
    + unfold scalar_fp_compare_sail_body. now rewrite scalar_sail_fp_accrue_none.
    + now apply scalar_fp_compare_writeback_hart_agrees.
Qed.

Theorem sail_scalar_fp_move_from_x_body_agrees fallback h s fmt rd rs1 :
  R_hart h s ->
  exists value trace,
    @eval_fp_from_int_instr SailFloatOps h (I_FMvXToF fmt rd rs1) = Some (fflag_NONE, value) /\
    sail_run (with_registers fallback) (Sail.execute (scalar_fp_move_from_x_sail_instr fmt rd rs1))
      s Sail.RETIRE_SUCCESS (scalar_fp_binary_sail_body s rd value fflag_NONE) trace /\
    R_hart (scalar_fp_binary_source_body h rd value fflag_NONE)
      (scalar_fp_binary_sail_body s rd value fflag_NONE).
Proof.
  intros Hrel.
  assert (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false).
  { change (Sail.privLevel_is_virtual (ST.register_lookup SailPostlude.sail_priv_reg s) = false).
    pose proof (R_hart_privilege _ _ Hrel) as Hp. unfold R_privilege in Hp.
    rewrite Hp. destruct (hart_priv h); reflexivity. }
  destruct (scalar_fp_move_from_x_runs fallback s fmt rd rs1 Hvirt) as (tr & Hrun).
  exists (scalar_fp_move_from_x_value fmt (sail_xread s rs1)), tr. split.
  - destruct fmt; cbn [eval_fp_from_int_instr scalar_fp_move_from_x_value];
      now rewrite (R_hart_xregs _ _ Hrel rs1).
  - split.
    + unfold scalar_fp_binary_sail_body. now rewrite scalar_sail_fp_accrue_none.
    + now apply scalar_fp_binary_writeback_hart_agrees.
Qed.

Lemma scalar_fp_move_to_x_source_retires `{FloatOps} cfg irqs mtime h raw fmt
    rd rs1 tlb ic txns flags value :
  let fetched := set_icache (set_tlb h tlb) ic in
  let ins := I_FMvFToX fmt rd rs1 in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some ins) tlb ic) ->
  eval_fp_to_int_instr fetched ins = Some (flags, value) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (scalar_fp_compare_source_body fetched rd value flags) (bv_add_Z (hart_pc h) 4)).
Proof.
  intros fetched ins Hwait Hnone Henabled Hfetch Heval.
  assert (Heval_old : eval_fp_to_int_instr h ins = Some (flags, value)).
  { unfold ins, fetched in *. destruct fmt; exact Heval. }
  unfold scalar_fp_compare_source_body, fetched.
  eapply StepUsing_FP_WriteXreg with (ins := ins);
    [exact Hwait | exact Hnone | exact Hfetch | exact Henabled | reflexivity | exact Heval_old].
Qed.

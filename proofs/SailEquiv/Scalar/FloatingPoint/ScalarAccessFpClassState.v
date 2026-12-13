(** * Full architectural FCLASS.S/D writeback and source retirement *)
From Stdlib Require Import ZArith FunctionalExtensionality.
From stdpp Require Import bitvector.definitions bitvector.tactics.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailWordOps HartStateEquiv
  FloatEquiv_Dirty FloatEquiv_Op FloatEquiv_CmpClass ScalarAccessFpCompareState.

Open Scope Z_scope.

Definition scalar_fp_class_sail_instr fmt (rd : reg_id) (rs1 : freg_id) : ST.instruction :=
  match fmt with
  | Fp32 => ST.F_UN_TYPE_X_S (ST.Fregidx rs1, ST.Regidx rd, ST.FCLASS_S)
  | Fp64 => ST.F_UN_X_TYPE_D (ST.Fregidx rs1, ST.Regidx rd, ST.FCLASS_D)
  end.

(** The classification execute path writes only the integer destination.
    Applying the shared writeback with zero incoming flags has that same state. *)
Lemma scalar_sail_fp_accrue_none s : fp_accrue_fflags s fflag_NONE = s.
Proof.
  unfold fp_accrue_fflags, fflag_NONE. cbn beta zeta.
  set (old := fp_get_fflags (ST.register_lookup fp_fcsr_reg s)).
  change (@or_vec 5 old (Z_to_bv 5 0)) with (bv_or old (Z_to_bv 5 0)).
  assert (Hflags : bv_or old (Z_to_bv 5 0) = old) by (apply bv_or_0_r; reflexivity).
  rewrite Hflags.
  assert (Hsame : @neq_vec 5 old old = false).
  { unfold neq_vec. assert (Heq : @eq_vec 5 old old = true) by (apply eq_vec_true_iff; reflexivity).
    now rewrite Heq. }
  rewrite Hsame. unfold old.
  rewrite fp_set_fflags_eq, fp_get_fflags_eq, bv_set_field_zero_extract32.
  unfold fp_fcsr_reg, ST.register_set.
  destruct s. cbn [ST.register_lookup]. f_equal.
  apply functional_extensionality. intro r. destruct r; reflexivity.
Qed.

Theorem sail_scalar_fp_class_body_agrees fallback h s fmt rd rs1 :
  R_hart h s ->
  exists value trace,
    @eval_fp_to_int_instr SailFloatOps h (I_FClass fmt rd rs1) = Some (fflag_NONE, value) /\
    sail_run (with_registers fallback) (Sail.execute (scalar_fp_class_sail_instr fmt rd rs1))
      s Sail.RETIRE_SUCCESS (scalar_fp_compare_sail_body s rd value fflag_NONE) trace /\
    R_hart (scalar_fp_compare_source_body h rd value fflag_NONE)
      (scalar_fp_compare_sail_body s rd value fflag_NONE).
Proof.
  intros Hrel.
  pose proof (R_hart_xregs _ _ Hrel) as Hx.
  pose proof (R_hart_fregs _ _ Hrel) as Hfregs.
  pose proof (R_hart_fcsr _ _ Hrel) as Hfcsr.
  destruct fmt.
  - destruct (execute_FCLASS_S_agrees fallback h s rd rs1 Hx Hfregs Hfcsr)
      as (tr & Hrun & Hsource & _).
    eexists _, tr. split; [exact Hsource|]. split.
    + unfold scalar_fp_compare_sail_body. now rewrite scalar_sail_fp_accrue_none.
    + now apply scalar_fp_compare_writeback_hart_agrees.
  - destruct (execute_FCLASS_D_agrees fallback h s rd rs1 Hx Hfregs Hfcsr)
      as (tr & Hrun & Hsource & _).
    eexists _, tr. split; [exact Hsource|]. split.
    + unfold scalar_fp_compare_sail_body. now rewrite scalar_sail_fp_accrue_none.
    + now apply scalar_fp_compare_writeback_hart_agrees.
Qed.

Lemma scalar_fp_class_source_retires `{FloatOps} cfg irqs mtime h raw fmt
    rd rs1 tlb ic txns flags value :
  let fetched := set_icache (set_tlb h tlb) ic in
  let ins := I_FClass fmt rd rs1 in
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

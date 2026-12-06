(** * Relating generated FMIN/FMAX bodies with explicit IEEE operand ordering *)
From Stdlib Require Import List ZArith Bool.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv MachineRegisterEquiv SailPostlude
  FloatEquiv_Dirty FloatEquiv_Freg FloatEquiv_MinMax ScalarAccessFpMinMaxEval
  ScalarAccessFpBinaryState.

Definition scalar_fp_minmax_sail_instr fmt op (rd rs1 rs2 : freg_id) : ST.instruction :=
  match fmt with
  | Fp32 => ST.F_BIN_TYPE_F_S (ST.Fregidx rs2, ST.Fregidx rs1, ST.Fregidx rd, fp_sail_op_S op)
  | Fp64 => ST.F_BIN_F_TYPE_D (ST.Fregidx rs2, ST.Fregidx rs1, ST.Fregidx rd, fp_sail_op_D op)
  end.

Theorem sail_scalar_fp_minmax_body_agrees fallback h s fmt op rd rs1 rs2 :
  R_hart h s ->
  exists flags value trace,
    @eval_fp_arith_instr SailFloatOps h (I_FMinMax fmt op rd rs1 rs2) = Some (flags, value) /\
    sail_run (with_registers fallback) (Sail.execute (scalar_fp_minmax_sail_instr fmt op rd rs1 rs2))
      s Sail.RETIRE_SUCCESS (scalar_fp_binary_sail_body s rd value flags) trace /\
    R_hart (scalar_fp_binary_source_body h rd value flags)
      (scalar_fp_binary_sail_body s rd value flags).
Proof.
  intros Hrel.
  pose proof (R_hart_fcsr _ _ Hrel) as Hfcsr.
  pose proof (R_hart_fregs _ _ Hrel) as Hfregs.
  assert (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false).
  { change (Sail.privLevel_is_virtual (ST.register_lookup SailPostlude.sail_priv_reg s) = false).
    pose proof (R_hart_privilege _ _ Hrel) as Hp. unfold R_privilege in Hp.
    rewrite Hp. destruct (hart_priv h); reflexivity. }
  destruct fmt.
  - set (x := unbox_f32 (sail_fread s rs1)) in *.
    set (y := unbox_f32 (sail_fread s rs2)) in *.
    destruct (fp_sail_min_S op x y) as [flags result] eqn:Hsail.
    pose proof (sail_fp_minmax_S_selection op x y) as Hagreement.
    rewrite Hsail in Hagreement.
    assert (Heval : @eval_fp_arith_instr SailFloatOps h
      (I_FMinMax Fp32 op rd rs1 rs2) = Some (flags, box_f32 result)).
    { cbn [eval_fp_arith_instr]. unfold read_freg. rewrite (Hfregs rs1), (Hfregs rs2).
      fold x y. destruct op; cbn beta iota zeta in Hagreement |- *; now rewrite <- Hagreement. }
    destruct (execute_FMINMAX_S_agrees fallback h s rd rs1 rs2 op flags result
      Hfregs Hfcsr Hvirt Hsail Heval) as (trace & Hrun & _).
    exists flags, (box_f32 result), trace. split; [exact Heval|]. split; [exact Hrun|].
    now apply scalar_fp_binary_writeback_hart_agrees.
  - set (x := sail_fread s rs1) in *.
    set (y := sail_fread s rs2) in *.
    destruct (fp_sail_min_D op x y) as [flags result] eqn:Hsail.
    pose proof (sail_fp_minmax_D_selection op x y) as Hagreement.
    rewrite Hsail in Hagreement.
    assert (Heval : @eval_fp_arith_instr SailFloatOps h
      (I_FMinMax Fp64 op rd rs1 rs2) = Some (flags, result)).
    { cbn [eval_fp_arith_instr]. unfold read_freg. rewrite (Hfregs rs1), (Hfregs rs2).
      fold x y. destruct op; cbn beta iota zeta in Hagreement |- *; now rewrite <- Hagreement. }
    destruct (execute_FMINMAX_D_agrees fallback h s rd rs1 rs2 op flags result
      Hfregs Hfcsr Hvirt Hsail Heval) as (trace & Hrun & _).
    exists flags, result, trace. split; [exact Heval|]. split; [exact Hrun|].
    now apply scalar_fp_binary_writeback_hart_agrees.
Qed.

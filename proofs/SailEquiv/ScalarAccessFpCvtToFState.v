(** * Related architectural state after integer and precision conversion to FP *)
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  HartStateEquiv MachineRegisterEquiv FloatEquiv_Cvt FloatEquiv_Freg FloatEquiv_Dirty
  ScalarAccessFpBinaryState.

#[local] Existing Instance SailFloatOps.

Definition scalar_fp_i2f_sail_instr fmt ifmt rm_in (rd : freg_id) (rs1 : reg_id) :
    ST.instruction :=
  match fmt with
  | Fp32 => ST.F_UN_RM_XF_TYPE_S (ST.Regidx rs1, rm_in, ST.Fregidx rd, vm_i2f_op_S ifmt)
  | Fp64 => ST.F_UN_RM_XF_TYPE_D (ST.Regidx rs1, rm_in, ST.Fregidx rd, vm_i2f_op_D ifmt)
  end.

Definition scalar_fp_f2f_sail_instr fmt rm_in (rd rs1 : freg_id) : ST.instruction :=
  ST.F_UN_RM_FF_TYPE_D (ST.Fregidx rs1, rm_in, ST.Fregidx rd,
    match fmt with Fp32 => ST.FCVT_S_D | Fp64 => ST.FCVT_D_S end).

Local Lemma scalar_cvt_nonvirtual h s :
  R_hart h s -> Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false.
Proof.
  intro Hrel.
  change (Sail.privLevel_is_virtual (ST.register_lookup SailPostlude.sail_priv_reg s) = false).
  pose proof (R_hart_privilege _ _ Hrel) as Hp. unfold R_privilege in Hp.
  rewrite Hp. destruct (hart_priv h); reflexivity.
Qed.

Theorem scalar_sail_fp_i2f_state_agrees fallback h s fmt ifmt rm_in rm rd rs1 :
  let raw_rm := Sail.encdec_rounding_mode_forwards rm_in in
  R_hart h s ->
  resolve_rm raw_rm (csr_fcsr (hart_csr h)) = Some rm ->
  exists flags value trace,
    eval_fp_from_int_instr h (I_FCvtIToF fmt ifmt raw_rm rd rs1) = Some (flags, value) /\
    sail_run (with_registers fallback)
      (Sail.execute (scalar_fp_i2f_sail_instr fmt ifmt rm_in rd rs1))
      s Sail.RETIRE_SUCCESS (scalar_fp_binary_sail_body s rd value flags) trace /\
    R_hart (scalar_fp_binary_source_body h rd value flags)
      (scalar_fp_binary_sail_body s rd value flags).
Proof.
  intros raw_rm Hrel Hrm.
  pose proof (R_hart_fcsr _ _ Hrel) as Hfcsr.
  pose proof (R_hart_fregs _ _ Hrel) as Hfregs.
  pose proof (R_hart_xregs _ _ Hrel) as Hxregs.
  pose proof (scalar_fp_select_rounding_agrees fallback (hart_csr h) s rm_in rm Hfcsr Hrm)
    as Hselect.
  pose proof (scalar_cvt_nonvirtual h s Hrel) as Hvirt.
  destruct fmt.
  - destruct (vm_i2f_S ifmt rm (read_xreg h rs1)) as [flags result] eqn:Heval.
    destruct (execute_F_UN_RM_XF_TYPE_S_agrees fallback h s rd rs1 ifmt rm_in raw_rm rm
      (scalar_fp_sail_rm rm) flags result Hrm (scalar_fp_sail_rm_bits rm)
      Hselect Hxregs Hfregs Hfcsr Hvirt Heval) as (trace & Hrun & Hsource & _).
    exists flags, (box_f32 result), trace. split; [exact Hsource|]. split; [exact Hrun|].
    now apply scalar_fp_binary_writeback_hart_agrees.
  - destruct (vm_i2f_D ifmt rm (read_xreg h rs1)) as [flags result] eqn:Heval.
    destruct (execute_F_UN_RM_XF_TYPE_D_agrees fallback h s rd rs1 ifmt rm_in raw_rm rm
      (scalar_fp_sail_rm rm) flags result Hrm (scalar_fp_sail_rm_bits rm)
      Hselect Hxregs Hfregs Hfcsr Hvirt Heval) as (trace & Hrun & Hsource & _).
    exists flags, result, trace. split; [exact Hsource|]. split; [exact Hrun|].
    now apply scalar_fp_binary_writeback_hart_agrees.
Qed.

Theorem scalar_sail_fp_f2f_state_agrees fallback h s fmt rm_in rm rd rs1 :
  let raw_rm := Sail.encdec_rounding_mode_forwards rm_in in
  R_hart h s ->
  resolve_rm raw_rm (csr_fcsr (hart_csr h)) = Some rm ->
  exists flags value trace,
    eval_fp_arith_instr h (I_FCvtFF fmt raw_rm rd rs1) = Some (flags, value) /\
    sail_run (with_registers fallback)
      (Sail.execute (scalar_fp_f2f_sail_instr fmt rm_in rd rs1))
      s Sail.RETIRE_SUCCESS (scalar_fp_binary_sail_body s rd value flags) trace /\
    R_hart (scalar_fp_binary_source_body h rd value flags)
      (scalar_fp_binary_sail_body s rd value flags).
Proof.
  intros raw_rm Hrel Hrm.
  pose proof (R_hart_fcsr _ _ Hrel) as Hfcsr.
  pose proof (R_hart_fregs _ _ Hrel) as Hfregs.
  pose proof (scalar_fp_select_rounding_agrees fallback (hart_csr h) s rm_in rm Hfcsr Hrm)
    as Hselect.
  pose proof (scalar_cvt_nonvirtual h s Hrel) as Hvirt.
  destruct fmt.
  - destruct (vm_SD rm (sail_fread s rs1)) as [flags result] eqn:Heval.
    destruct (execute_FCVT_S_D_agrees fallback h s rd rs1 rm_in raw_rm rm
      (scalar_fp_sail_rm rm) flags result Hrm (scalar_fp_sail_rm_bits rm)
      Hselect Hfregs Hfcsr Hvirt Heval) as (trace & Hrun & Hsource & _).
    exists flags, (box_f32 result), trace. split; [exact Hsource|]. split; [exact Hrun|].
    now apply scalar_fp_binary_writeback_hart_agrees.
  - destruct (vm_DS rm (unbox_f32 (sail_fread s rs1))) as [flags result] eqn:Heval.
    destruct (execute_FCVT_D_S_agrees fallback h s rd rs1 rm_in raw_rm rm
      (scalar_fp_sail_rm rm) flags result Hrm (scalar_fp_sail_rm_bits rm)
      Hselect Hfregs Hfcsr Hvirt Heval) as (trace & Hrun & Hsource & _).
    exists flags, result, trace. split; [exact Hsource|]. split; [exact Hrun|].
    now apply scalar_fp_binary_writeback_hart_agrees.
Qed.

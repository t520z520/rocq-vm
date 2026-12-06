(** * FP to integer conversion execution on the shared scalar board wrapper *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude HartStateEquiv
  FloatEquiv_Cvt FloatEquiv_Freg ScalarAccessFpCompareState FloatEquiv_Dirty.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Definition scalar_fp_f2i_s_sail_instr (fmt : FpIntFmt) (rd : reg_id)
    (rs1 : freg_id) (rm : ST.rounding_mode) : ST.instruction :=
  ST.F_UN_RM_FX_TYPE_S (ST.Fregidx rs1, rm, ST.Regidx rd, vm_f2i_op_S fmt).

Definition scalar_fp_f2i_d_sail_instr (fmt : FpIntFmt) (rd : reg_id)
    (rs1 : freg_id) (rm : ST.rounding_mode) : ST.instruction :=
  ST.F_UN_RM_FX_TYPE_D (ST.Fregidx rs1, rm, ST.Regidx rd, vm_f2i_op_D fmt).

Definition scalar_fp_f2i_sail_instr_for (fmt : FpWidth) (ifmt : FpIntFmt)
    (rd : reg_id) (rs1 : freg_id) (rm : ST.rounding_mode) : ST.instruction :=
  match fmt with
  | Fp32 => scalar_fp_f2i_s_sail_instr ifmt rd rs1 rm
  | Fp64 => scalar_fp_f2i_d_sail_instr ifmt rd rs1 rm
  end.

(** The generated S-format execution theorem supplies the same accrued-flags
    and integer-register writeback used by the board's generic FP-to-X macro. *)
Theorem scalar_sail_fp_f2i_s_body_agrees fallback h s fmt rm_in rm_raw
    rm_vm rm_sail rd rs1 flags value :
  R_hart h s ->
  resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm ->
  Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr) ->
  Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false ->
  vm_f2i_S fmt rm_vm (unbox_f32 (sail_fread s rs1)) = (flags, value) ->
  exists trace,
    sail_run (with_registers fallback)
      (Sail.execute (scalar_fp_f2i_s_sail_instr fmt rd rs1 rm_in))
      s Sail.RETIRE_SUCCESS (scalar_fp_compare_sail_body s rd value flags) trace /\
    eval_fp_to_int_instr h (I_FCvtFToI Fp32 fmt rm_raw rd rs1) = Some (flags, value) /\
    R_hart (scalar_fp_compare_source_body h rd value flags)
      (scalar_fp_compare_sail_body s rd value flags).
Proof.
  intros Hrel Hresolve Hround Hselect Hvirt Heval.
  destruct (execute_F_UN_RM_FX_TYPE_S_agrees fallback h s rd rs1 fmt rm_in rm_raw
    rm_vm rm_sail flags value Hresolve Hround Hselect
    (R_hart_xregs _ _ Hrel) (R_hart_fregs _ _ Hrel) (R_hart_fcsr _ _ Hrel)
    Hvirt Heval) as (trace & Hrun & Heval' & _ & _ & _).
  exists trace. split; [exact Hrun|]. split; [exact Heval'|].
  now apply scalar_fp_compare_writeback_hart_agrees.
Qed.

Theorem scalar_sail_fp_f2i_d_body_agrees fallback h s fmt rm_in rm_raw
    rm_vm rm_sail rd rs1 flags value :
  R_hart h s ->
  resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm ->
  Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr) ->
  Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false ->
  vm_f2i_D fmt rm_vm (sail_fread s rs1) = (flags, value) ->
  exists trace,
    sail_run (with_registers fallback)
      (Sail.execute (scalar_fp_f2i_d_sail_instr fmt rd rs1 rm_in))
      s Sail.RETIRE_SUCCESS (scalar_fp_compare_sail_body s rd value flags) trace /\
    eval_fp_to_int_instr h (I_FCvtFToI Fp64 fmt rm_raw rd rs1) = Some (flags, value) /\
    R_hart (scalar_fp_compare_source_body h rd value flags)
      (scalar_fp_compare_sail_body s rd value flags).
Proof.
  intros Hrel Hresolve Hround Hselect Hvirt Heval.
  destruct (execute_F_UN_RM_FX_TYPE_D_agrees fallback h s rd rs1 fmt rm_in rm_raw
    rm_vm rm_sail flags value Hresolve Hround Hselect
    (R_hart_xregs _ _ Hrel) (R_hart_fregs _ _ Hrel) (R_hart_fcsr _ _ Hrel)
    Hvirt Heval) as (trace & Hrun & Heval' & _ & _ & _).
  exists trace. split; [exact Hrun|]. split; [exact Heval'|].
  now apply scalar_fp_compare_writeback_hart_agrees.
Qed.

Theorem scalar_sail_fp_f2i_body_agrees fallback h s fmt ifmt rm_in rm_raw
    rm_vm rm_sail rd rs1 flags value :
  R_hart h s ->
  resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm ->
  Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr) ->
  Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false ->
  (match fmt with
   | Fp32 => vm_f2i_S ifmt rm_vm (unbox_f32 (sail_fread s rs1))
   | Fp64 => vm_f2i_D ifmt rm_vm (sail_fread s rs1)
   end) = (flags, value) ->
  exists trace,
    sail_run (with_registers fallback)
      (Sail.execute (scalar_fp_f2i_sail_instr_for fmt ifmt rd rs1 rm_in))
      s Sail.RETIRE_SUCCESS (scalar_fp_compare_sail_body s rd value flags) trace /\
    eval_fp_to_int_instr h (I_FCvtFToI fmt ifmt rm_raw rd rs1) = Some (flags, value) /\
    R_hart (scalar_fp_compare_source_body h rd value flags)
      (scalar_fp_compare_sail_body s rd value flags).
Proof.
  intros Hrel Hresolve Hround Hselect Hvirt Heval.
  destruct fmt.
  - eapply scalar_sail_fp_f2i_s_body_agrees; eassumption.
  - eapply scalar_sail_fp_f2i_d_body_agrees; eassumption.
Qed.

(** The RV source retirement side uses the generic FP-to-X rule. *)
Lemma scalar_fp_f2i_source_retires cfg irqs mtime h raw source_insn
    rd tlb ic txns flags value :
  let fetched := set_icache (set_tlb h tlb) ic in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb ic) ->
  fp_dst_xreg source_insn = Some rd ->
  eval_fp_to_int_instr fetched source_insn = Some (flags, value) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (scalar_fp_compare_source_body fetched rd value flags)
      (bv_add_Z (hart_pc h) 4)).
Proof.
  intros fetched Hwait Hnone Henabled Hfetch Hdst Heval.
  unfold scalar_fp_compare_source_body, fetched.
  eapply StepUsing_FP_WriteXreg with (ins := source_insn);
    [exact Hwait | exact Hnone | exact Hfetch | exact Henabled | exact Hdst | exact Heval].
Qed.

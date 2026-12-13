(** * Fused multiply-add with a full RV64F/D architectural state relation *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  MachineRegisterEquiv FloatEquiv_Freg FloatEquiv_Dirty FloatEquiv_Rel FloatEquiv_Fma ScalarAccessFpBinaryState.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Definition scalar_fp_fma_sail_instr fmt op rm_in (rd rs1 rs2 rs3 : freg_id) : ST.instruction :=
  match fmt with
  | Fp32 => ST.F_MADD_TYPE_S (ST.Fregidx rs3, ST.Fregidx rs2, ST.Fregidx rs1,
      rm_in, ST.Fregidx rd, fp_sail_fma_op_S op)
  | Fp64 => ST.F_MADD_TYPE_D (ST.Fregidx rs3, ST.Fregidx rs2, ST.Fregidx rs1,
      rm_in, ST.Fregidx rd, fp_sail_fma_op_D op)
  end.

Theorem sail_scalar_fp_fma_body_agrees fallback h s fmt op rm_in rm rd rs1 rs2 rs3 :
  let raw_rm := Sail.encdec_rounding_mode_forwards rm_in in
  R_hart h s ->
  resolve_rm raw_rm (csr_fcsr (hart_csr h)) = Some rm ->
  exists flags value trace,
    @eval_fp_arith_instr SailFloatOps h (I_FFma fmt op raw_rm rd rs1 rs2 rs3) = Some (flags, value) /\
    sail_run (with_registers fallback) (Sail.execute (scalar_fp_fma_sail_instr fmt op rm_in rd rs1 rs2 rs3))
      s Sail.RETIRE_SUCCESS (scalar_fp_binary_sail_body s rd value flags) trace /\
    R_hart (scalar_fp_binary_source_body h rd value flags)
      (scalar_fp_binary_sail_body s rd value flags).
Proof.
  intros raw_rm Hrel Hrm.
  pose proof (R_hart_fcsr _ _ Hrel) as Hfcsr.
  pose proof (R_hart_fregs _ _ Hrel) as Hfregs.
  pose proof (scalar_fp_select_rounding_agrees fallback (hart_csr h) s rm_in rm Hfcsr Hrm) as Hsel.
  assert (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false).
  { change (Sail.privLevel_is_virtual (ST.register_lookup SailPostlude.sail_priv_reg s) = false).
    pose proof (R_hart_privilege _ _ Hrel) as Hp. unfold R_privilege in Hp.
    rewrite Hp. destruct (hart_priv h); reflexivity. }
  destruct fmt.
  - destruct (fp_sail_fma_S op (scalar_fp_sail_rm rm)
      (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2))
      (unbox_f32 (sail_fread s rs3)))
      as (flags & result) eqn:Heval.
    destruct (execute_F_MADD_TYPE_S_agrees fallback h s rd rs1 rs2 rs3 op rm_in raw_rm rm (scalar_fp_sail_rm rm)
      flags result Hrm (scalar_fp_sail_rm_bits rm) Hsel Hfregs Hfcsr Hvirt Heval)
      as (tr & Hrun & Hsource & _).
    exists flags, (box_f32 result), tr. split; [exact Hsource|]. split; [exact Hrun|].
    now apply scalar_fp_binary_writeback_hart_agrees.
  - destruct (fp_sail_fma_D op (scalar_fp_sail_rm rm)
      (sail_fread s rs1) (sail_fread s rs2) (sail_fread s rs3))
      as (flags & result) eqn:Heval.
    destruct (execute_F_MADD_TYPE_D_agrees fallback h s rd rs1 rs2 rs3 op rm_in raw_rm rm (scalar_fp_sail_rm rm)
      flags result Hrm (scalar_fp_sail_rm_bits rm) Hsel Hfregs Hfcsr Hvirt Heval)
      as (tr & Hrun & Hsource & _).
    exists flags, result, tr. split; [exact Hsource|]. split; [exact Hrun|].
    now apply scalar_fp_binary_writeback_hart_agrees.
Qed.

Lemma scalar_fp_fma_source_retires `{FloatOps} cfg irqs mtime h raw fmt op rm_raw
    rd rs1 rs2 rs3 tlb ic txns flags value :
  let fetched := set_icache (set_tlb h tlb) ic in
  let ins := I_FFma fmt op rm_raw rd rs1 rs2 rs3 in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some ins) tlb ic) ->
  eval_fp_arith_instr fetched ins = Some (flags, value) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (scalar_fp_binary_source_body fetched rd value flags) (bv_add_Z (hart_pc h) 4)).
Proof.
  intros fetched ins Hwait Hnone Henabled Hfetch Heval.
  assert (Heval_old : eval_fp_arith_instr h ins = Some (flags, value)).
  { unfold ins, fetched in *. destruct fmt, op; exact Heval. }
  unfold scalar_fp_binary_source_body, fetched.
  eapply StepUsing_FP_WriteFreg with (ins := ins);
    [exact Hwait | exact Hnone | exact Hfetch | exact Henabled | reflexivity |].
  exact (or_introl Heval_old).
Qed.

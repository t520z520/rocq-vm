(** * Slot 16 event safety for typed rejected PMP CSR execution *)
From Stdlib Require Import List.
From SailStdpp Require Import Values Instances.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  XRegBridge CsrExecCore CsrComposition CsrEquiv_PlainRw CsrEquiv_DecodeMscratch
  HartStateEquiv MachineRegisterEquiv ClockBridge SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  ScalarAccessPrivPmpDenied ScalarAccessUnimplementedPmpDenied ScalarAccessPmpSlot16Trace
  ScalarAccessTryStepSlot16Trace ScalarAccessPmpcfgCsrrwSlot16Trace.

Import ListNotations.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Local Lemma scalar_doCSR_check_denied_slot16_safe_run fallback s addr rd op src access :
  Sail.check_CSR_result addr (ST.register_lookup sail_priv_reg s) access =
    ST.returnM (ST.CSR_Illegal tt) ->
  exists trace, sail_run (with_registers fallback)
    (Sail.doCSR addr src (ST.Regidx rd) op access)
    s (ST.Illegal_Instruction tt) s trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intro Hdenied.
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe fallback s sail_priv_reg)
    as (t_priv & Hread & Hsafe).
  exists (t_priv ++ []). split; [|now rewrite app_nil_r].
  unfold Sail.doCSR. eapply sail_run_bind; [exact Hread|].
  cbn beta iota zeta. rewrite Hdenied, bind_returnM_m. constructor.
Qed.

Theorem sail_execute_csr_check_denied_slot16_safe_run fallback s addr operand rd immediate op :
  (forall access, Sail.check_CSR_result addr (ST.register_lookup sail_priv_reg s) access =
    ST.returnM (ST.CSR_Illegal tt)) ->
  exists trace, sail_run (with_registers fallback)
    (Sail.execute (sail_csr_decoded addr operand rd immediate op))
    s (ST.Illegal_Instruction tt) s trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intro Hdenied. unfold sail_csr_decoded. destruct immediate.
  - rewrite execute_csr_imm_shape, execute_CSRImm_shape.
    apply scalar_doCSR_check_denied_slot16_safe_run, Hdenied.
  - rewrite execute_csr_reg_shape, execute_CSRReg_shape.
    destruct (ScalarAccessPmpcfgCsrrwSlot16Trace.cfg_safe_xread fallback s operand)
      as (t_x & Hx & Hsafe_x).
    destruct (scalar_doCSR_check_denied_slot16_safe_run fallback s addr rd op
      (sail_xread s operand)
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg)
        (Instances.generic_eq (ST.Regidx operand) Sail.zreg)) (Hdenied _))
      as (t_csr & Hcsr & Hsafe_csr).
    exists (t_x ++ t_csr). split.
    + eapply sail_run_bind; [exact Hx|exact Hcsr].
    + apply Forall_app; split; assumption.
Qed.

Theorem sail_scalar_execute_csr_check_denied_slot16_safe_trace board s mem
    addr operand rd immediate op outcome final trace :
  (forall access, Sail.check_CSR_result addr (ST.register_lookup sail_priv_reg s) access =
    ST.returnM (ST.CSR_Illegal tt)) ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.execute (sail_csr_decoded addr operand rd immediate op))
    (s, mem) outcome final trace ->
  outcome = ST.Illegal_Instruction tt /\ final = (s, mem) /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hdenied Hactual.
  destruct (sail_execute_csr_check_denied_slot16_safe_run reject_effects s
    addr operand rd immediate op Hdenied) as (expected & Hrun & Hsafe).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hrun) as Hphysical.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hphysical)
    as (Houtcome & Hfinal & ->).
  exact (conj Houtcome (conj Hfinal Hsafe)).
Qed.

Corollary sail_scalar_execute_priv_pmp_denied_slot16_safe_trace board s mem h
    target operand rd immediate op outcome final trace :
  R_hart h s ->
  scalar_priv_pmp_denied target (hart_priv h) ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.execute (scalar_priv_pmp_insn target operand rd immediate op))
    (s, mem) outcome final trace ->
  outcome = ST.Illegal_Instruction tt /\ final = (s, mem) /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hrel Hdenied Hactual.
  eapply sail_scalar_execute_csr_check_denied_slot16_safe_trace; [|exact Hactual].
  pose proof (R_hart_privilege _ _ Hrel) as Hpriv.
  change (ST.register_lookup sail_priv_reg s = sail_privilege_of (hart_priv h)) in Hpriv.
  rewrite Hpriv. intros access. now apply sail_priv_pmp_check_denied.
Qed.

Corollary sail_scalar_execute_unimplemented_pmp_denied_slot16_safe_trace board s mem h
    target operand rd immediate op outcome final trace :
  R_hart h s ->
  scalar_unimplemented_pmp_target target ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.execute (scalar_unimplemented_pmp_insn target operand rd immediate op))
    (s, mem) outcome final trace ->
  outcome = ST.Illegal_Instruction tt /\ final = (s, mem) /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hrel Hdenied Hactual.
  eapply sail_scalar_execute_csr_check_denied_slot16_safe_trace; [|exact Hactual].
  pose proof (R_hart_privilege _ _ Hrel) as Hpriv.
  change (ST.register_lookup sail_priv_reg s = sail_privilege_of (hart_priv h)) in Hpriv.
  rewrite Hpriv. intros access. now apply sail_unimplemented_pmp_check_denied.
Qed.

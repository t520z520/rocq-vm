
(** * Denied zero-source unprivileged counter instructions *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge ClockBridge
  CsrExecCore CsrComposition CsrEquiv_PlainRw CsrEquiv_TrapCsrs CsrEquiv_DecodeMscratch
  ScalarAccessMachineTrapCsrRead HartStateEquiv MachineRegisterEquiv SailIrqUpdate AmoEquiv_Op
  BExtEquiv_ZbbUnary ScalarAccessUserCounterRead CsrEquiv_SupervisorVecSatp
  ScalarAccessPmaRangeComposition SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Theorem sail_user_counter_check_denied fallback s h target :
  R_hart h s ->
  (hart_priv h = PrivU -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  counter_accessible (hart_csr h) (hart_priv h) (scalar_user_counter_index target) = false ->
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result (scalar_user_counter_addr target)
      (sail_privilege_of (hart_priv h)) ST.CSRRead) s (ST.CSR_Illegal tt) s tr.
Proof.
  intros Hrel HS Hdenied.
  pose proof (sail_user_counter_check_gate fallback s h target Hrel HS) as Hgate.
  now rewrite Hdenied in Hgate.
Qed.


Theorem scalar_user_counter_read_source_traps `{FloatOps} cfg irqs mtime h txns raw tlb ic
    target rd immediate clear :
  counter_accessible (hart_csr h) (hart_priv h) (scalar_user_counter_index target) = false ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (scalar_user_counter_read_source_insn target rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HTrap false (exception_code ExcIllegalInstr) (zext64 raw), HBus txns)
    (apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code ExcIllegalInstr) (zext64 raw)).
Proof.
  intros Hdenied Hwait Hnone Hfetch.
  eapply StepUsing_CSRFault with (op := machine_trap_csr_read_source_op clear)
    (ins := scalar_user_counter_read_source_insn target rd immediate clear)
    (rd := rd) (src_v := if immediate then zext64 rvc_x0 else read_xreg h rvc_x0)
    (do_write := false).
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold scalar_user_counter_read_source_insn, machine_trap_csr_read_source_op.
    destruct immediate, clear; [right | right | left | left]; exists rvc_x0; repeat split.
  - left. split; [destruct clear; reflexivity |].
    now rewrite scalar_user_counter_csr_read, Hdenied.
Qed.

Local Lemma scalar_user_counter_doCSR_denied fallback s h target rd op src :
  R_hart h s ->
  (hart_priv h = PrivU -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  counter_accessible (hart_csr h) (hart_priv h) (scalar_user_counter_index target) = false ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_user_counter_addr target) src (ST.Regidx rd) op ST.CSRRead)
    s (ST.Illegal_Instruction tt) s tr.
Proof.
  intros Hrel HS Hdenied.
  pose proof (R_hart_privilege _ _ Hrel) as Hpriv.
  change (ST.register_lookup sail_priv_reg s = sail_privilege_of (hart_priv h)) in Hpriv.
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as (tp & Hp).
  destruct (sail_user_counter_check_denied fallback s h target Hrel HS Hdenied) as (tc & Hc).
  exists (tp ++ tc ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  eapply sail_run_bind; [exact Hc | constructor].
Qed.

Theorem sail_execute_user_counter_denied fallback s h target rd immediate clear :
  R_hart h s ->
  (hart_priv h = PrivU -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  counter_accessible (hart_csr h) (hart_priv h) (scalar_user_counter_index target) = false ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (scalar_user_counter_read_insn target rd immediate clear))
    s (ST.Illegal_Instruction tt) s tr.
Proof.
  intros Hrel HS Hdenied.
  unfold scalar_user_counter_read_insn, machine_trap_csr_read_op, sail_csr_decoded.
  destruct immediate.
  - rewrite execute_csr_imm_shape, execute_CSRImm_shape.
    destruct (scalar_user_counter_doCSR_denied fallback s h target rd
      (if clear then ST.CSRRC else ST.CSRRS) (@Sail.zero_extend' 5 64 rvc_x0) Hrel HS Hdenied)
      as (tr & Hr).
    destruct clear; exists tr; exact Hr.
  - rewrite execute_csr_reg_shape, execute_CSRReg_shape.
    destruct (sail_rX_bits_runs fallback s rvc_x0) as (tx & Hx).
    destruct (scalar_user_counter_doCSR_denied fallback s h target rd
      (if clear then ST.CSRRC else ST.CSRRS) (sail_xread s rvc_x0) Hrel HS Hdenied)
      as (tr & Hr).
    destruct clear.
    all: exists (tx ++ tr)%list.
    all: eapply sail_run_bind; [exact Hx | exact Hr].
Qed.


Corollary sail_execute_user_counter_denied_physical board mem s h target rd immediate clear :
  R_hart h s ->
  (hart_priv h = PrivU -> exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  counter_accessible (hart_csr h) (hart_priv h) (scalar_user_counter_index target) = false ->
  exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (scalar_user_counter_read_insn target rd immediate clear))
    (s, mem) (ST.Illegal_Instruction tt) (s, mem) tr.
Proof.
  intros Hrel HS Hdenied.
  destruct (sail_execute_user_counter_denied reject_effects s h target rd immediate clear
    Hrel HS Hdenied) as (tr & Hr).
  exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.


(** * Supervisor stimecmp reads with a denied counter or timer gate *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate
  SailRunDeterminism ClockBridge XRegBridge CsrExecCore CsrEquiv_DecodeMscratch
  HartStateEquiv CsrEquiv_SupervisorVecSatp ScalarAccessMachineTrapCsrRead
  ScalarAccessMachineStimecmpRead ScalarAccessSupervisorStimecmpRead.

Import ListNotations.
Open Scope Z_scope.

Local Lemma sail_supervisor_stimecmp_doCSR_illegal fallback h s src rd op access :
  R_hart h s -> hart_priv h = PrivS ->
  stimecmp_accessible (hart_csr h) PrivS = false ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR sup_stimecmp_addr src rd op access)
    s (ST.Illegal_Instruction tt) s tr.
Proof.
  intros Hrel Hsource_priv Haccess HS.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Supervisor).
  { rewrite (R_hart_privilege h s Hrel), Hsource_priv. reflexivity. }
  destruct (sail_supervisor_stimecmp_check_agrees fallback h s access Hrel HS)
    as [tc Hc].
  rewrite Haccess in Hc.
  destruct (read_reg_runs fallback s sail_priv_reg) as [tp Hp].
  unfold Sail.doCSR. exists (tp ++ tc ++ [])%list.
  eapply sail_run_bind; [exact Hp |].
  cbn beta. rewrite Hpriv.
  eapply sail_run_bind; [exact Hc | constructor].
Qed.

Theorem sail_execute_supervisor_stimecmp_read_illegal fallback h s rd immediate clear :
  R_hart h s -> hart_priv h = PrivS ->
  stimecmp_accessible (hart_csr h) PrivS = false ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (machine_stimecmp_read_insn rd immediate clear))
    s (ST.Illegal_Instruction tt) s tr.
Proof.
  intros Hrel Hpriv Haccess HS.
  unfold machine_stimecmp_read_insn, sail_csr_decoded. destruct immediate.
  - rewrite execute_csr_imm_shape, execute_CSRImm_shape.
    exact (sail_supervisor_stimecmp_doCSR_illegal fallback h s _ _ _ _ Hrel Hpriv Haccess HS).
  - rewrite execute_csr_reg_shape, execute_CSRReg_shape.
    eapply bind_exists with (v := sail_xread s rvc_x0) (s1 := s).
    + exact (sail_rX_bits_runs fallback s rvc_x0).
    + cbn beta.
      exact (sail_supervisor_stimecmp_doCSR_illegal fallback h s _ _ _ _ Hrel Hpriv Haccess HS).
Qed.

Corollary sail_execute_supervisor_stimecmp_read_success_implies_access
    fallback h s rd immediate clear final trace :
  R_hart h s -> hart_priv h = PrivS ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  sail_run (with_registers fallback)
    (Sail.execute (machine_stimecmp_read_insn rd immediate clear)) s
    Sail.RETIRE_SUCCESS final trace ->
  stimecmp_accessible (hart_csr h) PrivS = true.
Proof.
  intros Hrel Hpriv HS Hrun.
  destruct (stimecmp_accessible (hart_csr h) PrivS) eqn:Haccess; [reflexivity |].
  destruct (sail_execute_supervisor_stimecmp_read_illegal fallback h s rd immediate clear
    Hrel Hpriv Haccess HS) as [tr Hillegal].
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hillegal) as [Hbad _].
  discriminate Hbad.
Qed.

Theorem supervisor_stimecmp_read_source_illegal `{FloatOps} cfg irqs mtime h txns raw tlb ic
    rd immediate clear :
  hart_priv h = PrivS ->
  stimecmp_accessible (hart_csr h) PrivS = false ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw
    (Some (machine_stimecmp_read_source_insn rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HTrap false (exception_code ExcIllegalInstr) (zext64 raw), HBus txns)
    (apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code ExcIllegalInstr) (zext64 raw)).
Proof.
  intros Hpriv Haccess Hwait Hnone Hfetch.
  eapply StepUsing_CSRFault with (op := machine_trap_csr_read_source_op clear)
    (ins := machine_stimecmp_read_source_insn rd immediate clear)
    (rd := rd) (src_v := if immediate then zext64 rvc_x0 else read_xreg h rvc_x0)
    (do_write := false).
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold machine_stimecmp_read_source_insn, machine_trap_csr_read_source_op.
    destruct immediate, clear; [right | right | left | left]; exists rvc_x0; repeat split.
  - left. split; [destruct clear; reflexivity |].
    rewrite Hpriv.
    change ((if stimecmp_accessible (hart_csr h) PrivS then
      Some (csr_stimecmp (hart_csr h)) else None) = None).
    now rewrite Haccess.
Qed.

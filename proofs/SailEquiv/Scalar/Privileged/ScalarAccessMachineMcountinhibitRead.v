(** * Machine reads of mcountinhibit through the four zero-source CSR encodings *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge ClockBridge
  CsrExecCore CsrComposition CsrEquiv_PlainRw CsrEquiv_TrapCsrs CsrEquiv_DecodeMscratch.

From RocqVMProofs.SailEquiv Require Import ScalarAccessMachineTrapCsrRead
  CounterCsrWrite CsrEquiv_SupervisorVecSatp.
From RocqVMProofs.SailEquiv Require CsrBodyMcountinhibit.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_mcountinhibit_addr : csr_addr := counter_csr_address WriteMcountinhibit.

Definition scalar_mcountinhibit_lookup s : word64 :=
  zext64 (ST.register_lookup sail_mcountinhibit_reg s).

Definition machine_mcountinhibit_read_source_insn rd immediate clear : Instr :=
  let op := machine_trap_csr_read_source_op clear in
  if immediate : bool then I_CSRImm op rd rvc_x0 scalar_mcountinhibit_addr
  else I_CSRReg op rd rvc_x0 scalar_mcountinhibit_addr.

Definition machine_mcountinhibit_read_insn rd immediate clear :=
  sail_csr_decoded scalar_mcountinhibit_addr rvc_x0 rd immediate (machine_trap_csr_read_op clear).

Definition machine_mcountinhibit_read_word rd immediate clear :=
  encode_csr_raw scalar_mcountinhibit_addr rvc_x0 rd immediate (machine_trap_csr_read_op clear).

Local Lemma check_CSR_result_mcountinhibit_machine_read :
  Sail.check_CSR_result scalar_mcountinhibit_addr ST.Machine ST.CSRRead =
    ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute; reflexivity. Qed.

Theorem sail_read_mcountinhibit_exact fallback s :
  exists tr, sail_run (with_registers fallback) (Sail.read_CSR scalar_mcountinhibit_addr)
    s (scalar_mcountinhibit_lookup s) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_mcountinhibit_reg)
      (fun w : mword 32 => ST.returnM (@Sail.zero_extend' 32 64 w)))
    s (scalar_mcountinhibit_lookup s) s tr).
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_mcountinhibit_reg) as (tr & Hr).
  exists (tr ++ [])%list.
  eapply sail_run_bind; [exact Hr |].
  cbn beta. rewrite zext64_word32_eq. constructor.
Qed.

Local Lemma machine_mcountinhibit_doCSR_read_runs fallback s rd op src :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR scalar_mcountinhibit_addr src (ST.Regidx rd) op ST.CSRRead)
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (scalar_mcountinhibit_lookup s)) tr.
Proof.
  intro Hpriv.
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as [tp Hp].
  destruct (sail_read_mcountinhibit_exact fallback s) as [tr Hr].
  destruct (sail_wX_bits_runs fallback s rd (scalar_mcountinhibit_lookup s)) as [tw Hw].
  exists (tp ++ tp ++ tr ++ tw ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv, check_CSR_result_mcountinhibit_machine_read, bind_returnM_m.
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  rewrite ext_check_CSR_true, sail_not_true.
  cbn beta iota zeta. unfold scalar_mcountinhibit_addr. rewrite CsrBodyMcountinhibit.eq_vec_mcountinhibit_344,
    CsrBodyMcountinhibit.eq_vec_mcountinhibit_144.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hr |].
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |]. constructor.
Qed.

Theorem sail_execute_machine_mcountinhibit_read fallback s rd immediate clear :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (machine_mcountinhibit_read_insn rd immediate clear))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (scalar_mcountinhibit_lookup s)) tr.
Proof.
  intro Hpriv. unfold machine_mcountinhibit_read_insn, machine_trap_csr_read_op, sail_csr_decoded.
  destruct immediate.
  - destruct (machine_mcountinhibit_doCSR_read_runs fallback s rd
      (if clear then ST.CSRRC else ST.CSRRS) (@Sail.zero_extend' 5 64 rvc_x0) Hpriv) as [tr Hrun].
    destruct clear;
      [exact (execute_csr_imm_from_doCSR fallback s scalar_mcountinhibit_addr rvc_x0 rd ST.CSRRC _ tr Hrun)
      |exact (execute_csr_imm_from_doCSR fallback s scalar_mcountinhibit_addr rvc_x0 rd ST.CSRRS _ tr Hrun)].
  - destruct (machine_mcountinhibit_doCSR_read_runs fallback s rd
      (if clear then ST.CSRRC else ST.CSRRS) (sail_xread s rvc_x0) Hpriv) as [tr Hrun].
    destruct clear;
      [exact (execute_csr_reg_from_doCSR fallback s scalar_mcountinhibit_addr rvc_x0 rd ST.CSRRC _ tr Hrun)
      |exact (execute_csr_reg_from_doCSR fallback s scalar_mcountinhibit_addr rvc_x0 rd ST.CSRRS _ tr Hrun)].
Qed.

Theorem machine_mcountinhibit_read_source_retires `{FloatOps} cfg irqs mtime h txns raw tlb ic
    rd immediate clear :
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (machine_mcountinhibit_read_source_insn rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (zext64 (csr_mcountinhibit (hart_csr h))))
      (bv_add_Z (hart_pc h) 4)).
Proof.
  intros Hpriv Hwait Hnone Hfetch.
  replace (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (zext64 (csr_mcountinhibit (hart_csr h))))
    (bv_add_Z (hart_pc h) 4))
  with (retire_csr_to (hart_csr h) scalar_mcountinhibit_addr false
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) (hart_csr h)) rd (zext64 (csr_mcountinhibit (hart_csr h))))
    (bv_add_Z (hart_pc h) 4)).
  2: { unfold retire_to, retire_csr_to, bump_counters, write_xreg.
       destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  eapply StepUsing_CSR with (op := machine_trap_csr_read_source_op clear)
    (ins := machine_mcountinhibit_read_source_insn rd immediate clear)
    (rd := rd) (src_v := if immediate then zext64 rvc_x0 else read_xreg h rvc_x0)
    (do_write := false) (old_v := zext64 (csr_mcountinhibit (hart_csr h))) (cs' := hart_csr h).
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold machine_mcountinhibit_read_source_insn, machine_trap_csr_read_source_op.
    destruct immediate, clear; [right | right | left | left]; exists rvc_x0; repeat split.
  - destruct clear; rewrite Hpriv; reflexivity.
  - destruct clear, immediate; reflexivity.
Qed.

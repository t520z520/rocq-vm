(** * Machine reads of misa through the four zero-source CSR encodings *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge ClockBridge
  CsrExecCore CsrComposition CsrEquiv_PlainRw CsrEquiv_TrapCsrs CsrEquiv_DecodeMscratch.

From RocqVMProofs.SailEquiv Require Import CsrEquiv_MisaConfigured ScalarAccessMachineTrapCsrRead.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_misa_addr : mword 12 := Z_to_bv 12 0x301.

Definition scalar_misa_lookup s : word64 := ST.register_lookup configured_misa_register s.

Local Lemma scalar_misa_read_runs fallback s :
  exists tr, sail_run (with_registers fallback) (Sail.read_CSR scalar_misa_addr) s
    (scalar_misa_lookup s) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.read_reg configured_misa_register) s (scalar_misa_lookup s) s tr).
  exact (SailPostlude.sail_read_reg_runs fallback s configured_misa_register).
Qed.

Definition machine_misa_read_source_insn rd immediate clear : Instr :=
  let op := machine_trap_csr_read_source_op clear in
  if immediate : bool then I_CSRImm op rd rvc_x0 scalar_misa_addr
  else I_CSRReg op rd rvc_x0 scalar_misa_addr.

Definition machine_misa_read_insn rd immediate clear :=
  sail_csr_decoded scalar_misa_addr rvc_x0 rd immediate (machine_trap_csr_read_op clear).

Definition machine_misa_read_word rd immediate clear :=
  encode_csr_raw scalar_misa_addr rvc_x0 rd immediate (machine_trap_csr_read_op clear).

Local Lemma machine_misa_addr_not_mip :
  @eq_vec 12 scalar_misa_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false.
Proof. reflexivity. Qed.

Local Lemma machine_misa_addr_not_sip :
  @eq_vec 12 scalar_misa_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false.
Proof. reflexivity. Qed.

Local Lemma machine_misa_check_runs fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result scalar_misa_addr ST.Machine ST.CSRRead) s (ST.CSR_Check_OK tt) s tr.
Proof.
  apply check_CSR_result_trap_always_ok_runs.
  vm_compute; reflexivity.
Qed.

Local Lemma machine_misa_doCSR_read_runs fallback s rd op src :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR scalar_misa_addr src (ST.Regidx rd) op ST.CSRRead)
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (scalar_misa_lookup s)) tr.
Proof.
  intro Hpriv.
  destruct (machine_misa_check_runs fallback s) as [tc Hc].
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as [tp Hp].
  destruct (scalar_misa_read_runs fallback s) as [tr Hr].
  destruct (sail_wX_bits_runs fallback s rd (scalar_misa_lookup s)) as [tw Hw].
  exists (tp ++ tc ++ tp ++ tr ++ tw ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  eapply sail_run_bind; [exact Hc |].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  rewrite ext_check_CSR_true, sail_not_true.
  cbn beta iota zeta. rewrite machine_misa_addr_not_mip, machine_misa_addr_not_sip.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hr |].
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |]. constructor.
Qed.

Theorem sail_execute_machine_misa_read fallback s rd immediate clear :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (machine_misa_read_insn rd immediate clear))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (scalar_misa_lookup s)) tr.
Proof.
  intro Hpriv. unfold machine_misa_read_insn, machine_trap_csr_read_op, sail_csr_decoded.
  destruct immediate.
  - destruct (machine_misa_doCSR_read_runs fallback s rd
      (if clear then ST.CSRRC else ST.CSRRS) (@Sail.zero_extend' 5 64 rvc_x0) Hpriv) as [tr Hrun].
    destruct clear;
      [exact (execute_csr_imm_from_doCSR fallback s scalar_misa_addr rvc_x0 rd ST.CSRRC _ tr Hrun)
      |exact (execute_csr_imm_from_doCSR fallback s scalar_misa_addr rvc_x0 rd ST.CSRRS _ tr Hrun)].
  - destruct (machine_misa_doCSR_read_runs fallback s rd
      (if clear then ST.CSRRC else ST.CSRRS) (sail_xread s rvc_x0) Hpriv) as [tr Hrun].
    destruct clear;
      [exact (execute_csr_reg_from_doCSR fallback s scalar_misa_addr rvc_x0 rd ST.CSRRC _ tr Hrun)
      |exact (execute_csr_reg_from_doCSR fallback s scalar_misa_addr rvc_x0 rd ST.CSRRS _ tr Hrun)].
Qed.

Theorem machine_misa_read_source_retires `{FloatOps} cfg irqs mtime h txns raw tlb ic
    rd immediate clear :
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (machine_misa_read_source_insn rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (csr_misa (hart_csr h)))
      (bv_add_Z (hart_pc h) 4)).
Proof.
  intros Hpriv Hwait Hnone Hfetch.
  replace (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (csr_misa (hart_csr h)))
    (bv_add_Z (hart_pc h) 4))
  with (retire_csr_to (hart_csr h) scalar_misa_addr false
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) (hart_csr h)) rd (csr_misa (hart_csr h)))
    (bv_add_Z (hart_pc h) 4)).
  2: { unfold retire_to, retire_csr_to, bump_counters, write_xreg.
       destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  eapply StepUsing_CSR with (op := machine_trap_csr_read_source_op clear)
    (ins := machine_misa_read_source_insn rd immediate clear)
    (rd := rd) (src_v := if immediate then zext64 rvc_x0 else read_xreg h rvc_x0)
    (do_write := false) (old_v := csr_misa (hart_csr h)) (cs' := hart_csr h).
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold machine_misa_read_source_insn, machine_trap_csr_read_source_op.
    destruct immediate, clear; [right | right | left | left]; exists rvc_x0; repeat split.
  - destruct clear; rewrite Hpriv; reflexivity.
  - destruct clear, immediate; reflexivity.
Qed.

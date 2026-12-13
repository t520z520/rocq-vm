(** * Machine reads of medeleg, mideleg, and mie through the four zero-source CSR encodings *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge ClockBridge
  CsrExecCore CsrComposition CsrEquiv_PlainRw CsrEquiv_TrapCsrs CsrEquiv_DecodeMscratch.

From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Inductive machine_trap_csr := TrapMedeleg | TrapMideleg | TrapMie.

Definition machine_trap_csr_read_addr csr : csr_addr :=
  match csr with
  | TrapMedeleg => trap_medeleg_addr
  | TrapMideleg => trap_mideleg_addr
  | TrapMie => trap_mie_addr
  end.

Definition machine_trap_csr_read_register csr : ST.register_bitvector_64 :=
  match csr with
  | TrapMedeleg => ST.medeleg
  | TrapMideleg => ST.mideleg
  | TrapMie => ST.mie
  end.

Definition machine_trap_csr_read_reg csr : ST.register :=
  ST.R_bitvector_64 (machine_trap_csr_read_register csr).

Definition machine_trap_csr_value csr cs : word64 :=
  match csr with
  | TrapMedeleg => csr_medeleg cs
  | TrapMideleg => csr_mideleg cs
  | TrapMie => csr_mie cs
  end.

Definition machine_trap_csr_read_op clear : ST.csrop := if clear : bool then ST.CSRRC else ST.CSRRS.
Definition machine_trap_csr_read_source_op clear := if clear : bool then CsrRC else CsrRS.

Definition machine_trap_csr_read_source_insn csr rd immediate clear : Instr :=
  let op := machine_trap_csr_read_source_op clear in
  if immediate : bool then I_CSRImm op rd rvc_x0 (machine_trap_csr_read_addr csr)
  else I_CSRReg op rd rvc_x0 (machine_trap_csr_read_addr csr).

Definition machine_trap_csr_read_insn csr rd immediate clear :=
  sail_csr_decoded (machine_trap_csr_read_addr csr) rvc_x0 rd immediate (machine_trap_csr_read_op clear).

Definition machine_trap_csr_read_word csr rd immediate clear :=
  encode_csr_raw (machine_trap_csr_read_addr csr) rvc_x0 rd immediate (machine_trap_csr_read_op clear).

Local Lemma machine_trap_csr_addr_not_mip csr :
  @eq_vec 12 (machine_trap_csr_read_addr csr)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false.
Proof. destruct csr; reflexivity. Qed.

Local Lemma machine_trap_csr_addr_not_sip csr :
  @eq_vec 12 (machine_trap_csr_read_addr csr)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false.
Proof. destruct csr; reflexivity. Qed.

Local Lemma machine_trap_csr_check_runs fallback s csr :
  (exists tr, sail_run (with_registers fallback) (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result (machine_trap_csr_read_addr csr) ST.Machine ST.CSRRead)
    s (ST.CSR_Check_OK tt) s tr.
Proof.
  intro HS. destruct csr.
  - exact (check_CSR_medeleg_machine_runs fallback s ST.CSRRead HS).
  - exact (check_CSR_mideleg_machine_runs fallback s ST.CSRRead HS).
  - exact (check_CSR_result_trap_always_ok_runs fallback s _ _ check_CSR_mie_machine_read).
Qed.

Local Lemma machine_trap_csr_read_runs fallback s csr :
  exists tr, sail_run (with_registers fallback) (Sail.read_CSR (machine_trap_csr_read_addr csr))
    s (ST.register_lookup (machine_trap_csr_read_reg csr) s) s tr.
Proof.
  destruct csr.
  - exact (sail_read_medeleg_exact fallback s).
  - exact (sail_read_mideleg_exact fallback s).
  - exact (sail_read_mie_exact fallback s).
Qed.

Local Lemma machine_trap_csr_doCSR_read_runs fallback s csr rd op src :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (exists tr, sail_run (with_registers fallback) (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (machine_trap_csr_read_addr csr) src (ST.Regidx rd) op ST.CSRRead)
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (ST.register_lookup (machine_trap_csr_read_reg csr) s)) tr.
Proof.
  intros Hpriv HS.
  destruct (machine_trap_csr_check_runs fallback s csr HS) as [tc Hc].
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as [tp Hp].
  destruct (machine_trap_csr_read_runs fallback s csr) as [tr Hr].
  destruct (sail_wX_bits_runs fallback s rd (ST.register_lookup (machine_trap_csr_read_reg csr) s)) as [tw Hw].
  exists (tp ++ tc ++ tp ++ tr ++ tw ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  eapply sail_run_bind; [exact Hc |].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  rewrite ext_check_CSR_true, sail_not_true.
  cbn beta iota zeta. rewrite machine_trap_csr_addr_not_mip, machine_trap_csr_addr_not_sip.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hr |].
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |]. constructor.
Qed.

Theorem sail_execute_machine_trap_csr_read fallback s csr rd immediate clear :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (exists tr, sail_run (with_registers fallback) (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (machine_trap_csr_read_insn csr rd immediate clear))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (ST.register_lookup (machine_trap_csr_read_reg csr) s)) tr.
Proof.
  intros Hpriv HS. unfold machine_trap_csr_read_insn, machine_trap_csr_read_op, sail_csr_decoded.
  destruct immediate.
  - destruct (machine_trap_csr_doCSR_read_runs fallback s csr rd
      (if clear then ST.CSRRC else ST.CSRRS) (@Sail.zero_extend' 5 64 rvc_x0) Hpriv HS) as [tr Hrun].
    destruct clear;
      [exact (execute_csr_imm_from_doCSR fallback s (machine_trap_csr_read_addr csr) rvc_x0 rd ST.CSRRC _ tr Hrun)
      |exact (execute_csr_imm_from_doCSR fallback s (machine_trap_csr_read_addr csr) rvc_x0 rd ST.CSRRS _ tr Hrun)].
  - destruct (machine_trap_csr_doCSR_read_runs fallback s csr rd
      (if clear then ST.CSRRC else ST.CSRRS) (sail_xread s rvc_x0) Hpriv HS) as [tr Hrun].
    destruct clear;
      [exact (execute_csr_reg_from_doCSR fallback s (machine_trap_csr_read_addr csr) rvc_x0 rd ST.CSRRC _ tr Hrun)
      |exact (execute_csr_reg_from_doCSR fallback s (machine_trap_csr_read_addr csr) rvc_x0 rd ST.CSRRS _ tr Hrun)].
Qed.

Theorem machine_trap_csr_read_source_retires `{FloatOps} cfg irqs mtime h txns raw tlb ic
    csr rd immediate clear :
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (machine_trap_csr_read_source_insn csr rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (machine_trap_csr_value csr (hart_csr h)))
      (bv_add_Z (hart_pc h) 4)).
Proof.
  intros Hpriv Hwait Hnone Hfetch.
  replace (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (machine_trap_csr_value csr (hart_csr h)))
    (bv_add_Z (hart_pc h) 4))
  with (retire_csr_to (hart_csr h) (machine_trap_csr_read_addr csr) false
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) (hart_csr h)) rd (machine_trap_csr_value csr (hart_csr h)))
    (bv_add_Z (hart_pc h) 4)).
  2: { unfold retire_to, retire_csr_to, bump_counters, write_xreg.
       destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  eapply StepUsing_CSR with (op := machine_trap_csr_read_source_op clear)
    (ins := machine_trap_csr_read_source_insn csr rd immediate clear)
    (rd := rd) (src_v := if immediate then zext64 rvc_x0 else read_xreg h rvc_x0)
    (do_write := false) (old_v := machine_trap_csr_value csr (hart_csr h)) (cs' := hart_csr h).
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold machine_trap_csr_read_source_insn, machine_trap_csr_read_source_op.
    destruct immediate, clear; [right | right | left | left]; exists rvc_x0; repeat split.
  - destruct csr, clear; rewrite Hpriv; reflexivity.
  - destruct csr, clear, immediate; reflexivity.
Qed.

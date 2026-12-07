(** * Machine reads of mcounteren and scounteren through the four zero-source CSR encodings *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge ClockBridge
  CsrExecCore CsrComposition CsrEquiv_PlainRw CsrEquiv_TrapCsrs CsrEquiv_DecodeMscratch.

From RocqVMProofs.SailEquiv Require Import CsrEquiv_SupervisorVecSatp ScalarAccessMachineTrapCsrRead.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition machine_counteren_read_addr (supervisor : bool) : csr_addr :=
  if supervisor then sup_scounteren_addr else Z_to_bv 12 0x306.

Definition machine_counteren_read_register (supervisor : bool) : ST.register_bitvector_32 :=
  if supervisor then ST.scounteren else ST.mcounteren.

Definition machine_counteren_read_reg supervisor : ST.register :=
  ST.R_bitvector_32 (machine_counteren_read_register supervisor).

Definition machine_counteren_value (supervisor : bool) cs : word64 :=
  zext64 (if supervisor then csr_scounteren cs else csr_mcounteren cs).

Definition machine_counteren_lookup s supervisor : word64 :=
  zext64 (ST.register_lookup (machine_counteren_read_reg supervisor) s).

Definition machine_counteren_extension (supervisor : bool) :=
  if supervisor then ST.Ext_S else ST.Ext_U.

Definition machine_counteren_read_source_insn supervisor rd immediate clear : Instr :=
  let op := machine_trap_csr_read_source_op clear in
  if immediate : bool then I_CSRImm op rd rvc_x0 (machine_counteren_read_addr supervisor)
  else I_CSRReg op rd rvc_x0 (machine_counteren_read_addr supervisor).

Definition machine_counteren_read_insn supervisor rd immediate clear :=
  sail_csr_decoded (machine_counteren_read_addr supervisor) rvc_x0 rd immediate (machine_trap_csr_read_op clear).

Definition machine_counteren_read_word supervisor rd immediate clear :=
  encode_csr_raw (machine_counteren_read_addr supervisor) rvc_x0 rd immediate (machine_trap_csr_read_op clear).

Local Lemma machine_counteren_addr_not_mip supervisor :
  @eq_vec 12 (machine_counteren_read_addr supervisor)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false.
Proof. destruct supervisor; reflexivity. Qed.

Local Lemma machine_counteren_addr_not_sip supervisor :
  @eq_vec 12 (machine_counteren_read_addr supervisor)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false.
Proof. destruct supervisor; reflexivity. Qed.

Local Lemma machine_counteren_check_runs fallback s supervisor :
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled (machine_counteren_extension supervisor)) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result (machine_counteren_read_addr supervisor) ST.Machine ST.CSRRead)
    s (ST.CSR_Check_OK tt) s tr.
Proof.
  intros (te & Henabled).
  assert (Hcheck : Sail.check_CSR (machine_counteren_read_addr supervisor) ST.Machine ST.CSRRead =
    ST.Defs.bind (Sail.currentlyEnabled (machine_counteren_extension supervisor))
      (fun enabled => if enabled then ST.returnM true else ST.returnM false)).
  { destruct supervisor; vm_compute; reflexivity. }
  eexists. unfold Sail.check_CSR_result. rewrite Hcheck.
  eapply sail_run_bind;
    [eapply sail_run_bind; [exact Henabled | cbn beta iota zeta; constructor] |
     cbn beta iota zeta; constructor].
Qed.

Local Lemma machine_counteren_read_runs fallback s supervisor :
  exists tr, sail_run (with_registers fallback) (Sail.read_CSR (machine_counteren_read_addr supervisor))
    s (machine_counteren_lookup s supervisor) s tr.
Proof.
  destruct supervisor.
  - exact (sail_read_scounteren_exact fallback s).
  - change (exists tr, sail_run (with_registers fallback)
      (ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_32 ST.mcounteren))
        (fun w => ST.returnM (Sail.zero_extend' 64 w)))
      s (machine_counteren_lookup s false) s tr).
    destruct (SailPostlude.sail_read_reg_runs fallback s (ST.R_bitvector_32 ST.mcounteren)) as (tr & Hr).
    exists (tr ++ [])%list.
    eapply sail_run_bind; [exact Hr | cbn beta; rewrite zext64_word32_eq; constructor].
Qed.

Local Lemma machine_counteren_doCSR_read_runs fallback s supervisor rd op src :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (exists tr, sail_run (with_registers fallback) (Sail.currentlyEnabled (machine_counteren_extension supervisor)) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (machine_counteren_read_addr supervisor) src (ST.Regidx rd) op ST.CSRRead)
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (machine_counteren_lookup s supervisor)) tr.
Proof.
  intros Hpriv HS.
  destruct (machine_counteren_check_runs fallback s supervisor HS) as [tc Hc].
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as [tp Hp].
  destruct (machine_counteren_read_runs fallback s supervisor) as [tr Hr].
  destruct (sail_wX_bits_runs fallback s rd (machine_counteren_lookup s supervisor)) as [tw Hw].
  exists (tp ++ tc ++ tp ++ tr ++ tw ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  eapply sail_run_bind; [exact Hc |].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  rewrite ext_check_CSR_true, sail_not_true.
  cbn beta iota zeta. rewrite machine_counteren_addr_not_mip, machine_counteren_addr_not_sip.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hr |].
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |]. constructor.
Qed.

Theorem sail_execute_machine_counteren_read fallback s supervisor rd immediate clear :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (exists tr, sail_run (with_registers fallback) (Sail.currentlyEnabled (machine_counteren_extension supervisor)) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (machine_counteren_read_insn supervisor rd immediate clear))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (machine_counteren_lookup s supervisor)) tr.
Proof.
  intros Hpriv HS. unfold machine_counteren_read_insn, machine_trap_csr_read_op, sail_csr_decoded.
  destruct immediate.
  - destruct (machine_counteren_doCSR_read_runs fallback s supervisor rd
      (if clear then ST.CSRRC else ST.CSRRS) (@Sail.zero_extend' 5 64 rvc_x0) Hpriv HS) as [tr Hrun].
    destruct clear;
      [exact (execute_csr_imm_from_doCSR fallback s (machine_counteren_read_addr supervisor) rvc_x0 rd ST.CSRRC _ tr Hrun)
      |exact (execute_csr_imm_from_doCSR fallback s (machine_counteren_read_addr supervisor) rvc_x0 rd ST.CSRRS _ tr Hrun)].
  - destruct (machine_counteren_doCSR_read_runs fallback s supervisor rd
      (if clear then ST.CSRRC else ST.CSRRS) (sail_xread s rvc_x0) Hpriv HS) as [tr Hrun].
    destruct clear;
      [exact (execute_csr_reg_from_doCSR fallback s (machine_counteren_read_addr supervisor) rvc_x0 rd ST.CSRRC _ tr Hrun)
      |exact (execute_csr_reg_from_doCSR fallback s (machine_counteren_read_addr supervisor) rvc_x0 rd ST.CSRRS _ tr Hrun)].
Qed.

Theorem machine_counteren_read_source_retires `{FloatOps} cfg irqs mtime h txns raw tlb ic
    supervisor rd immediate clear :
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (machine_counteren_read_source_insn supervisor rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (machine_counteren_value supervisor (hart_csr h)))
      (bv_add_Z (hart_pc h) 4)).
Proof.
  intros Hpriv Hwait Hnone Hfetch.
  replace (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (machine_counteren_value supervisor (hart_csr h)))
    (bv_add_Z (hart_pc h) 4))
  with (retire_csr_to (hart_csr h) (machine_counteren_read_addr supervisor) false
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) (hart_csr h)) rd (machine_counteren_value supervisor (hart_csr h)))
    (bv_add_Z (hart_pc h) 4)).
  2: { unfold retire_to, retire_csr_to, bump_counters, write_xreg.
       destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  eapply StepUsing_CSR with (op := machine_trap_csr_read_source_op clear)
    (ins := machine_counteren_read_source_insn supervisor rd immediate clear)
    (rd := rd) (src_v := if immediate then zext64 rvc_x0 else read_xreg h rvc_x0)
    (do_write := false) (old_v := machine_counteren_value supervisor (hart_csr h)) (cs' := hart_csr h).
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold machine_counteren_read_source_insn, machine_trap_csr_read_source_op.
    destruct immediate, clear; [right | right | left | left]; exists rvc_x0; repeat split.
  - destruct supervisor, clear; rewrite Hpriv; reflexivity.
  - destruct supervisor, clear, immediate; reflexivity.
Qed.

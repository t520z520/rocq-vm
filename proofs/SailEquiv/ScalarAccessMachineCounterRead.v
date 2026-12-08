(** * Machine reads of mcycle and minstret through the four zero-source CSR encodings *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge ClockBridge
  CsrExecCore CsrComposition CsrEquiv_PlainRw CsrEquiv_TrapCsrs CsrEquiv_DecodeMscratch.

From RocqVMProofs.SailEquiv Require Import ScalarAccessMachineTrapCsrRead
  CounterCsrWrite CsrEquiv_SupervisorVecSatp CsrEquiv_TrapCsrs.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_machine_counter_addr (instret : bool) : csr_addr :=
  if instret then Z_to_bv 12 0xb02 else Z_to_bv 12 0xb00.

Definition scalar_machine_counter_value (instret : bool) (cs : CsrState) : word64 :=
  if instret then csr_minstret cs else csr_mcycle cs.

Definition scalar_machine_counter_lookup (instret : bool) s : word64 :=
  if instret then ST.register_lookup sail_minstret_reg s
  else ST.register_lookup sail_mcycle_reg s.

Lemma scalar_machine_counter_related instret cs s :
  R_counters cs s ->
  scalar_machine_counter_lookup instret s = scalar_machine_counter_value instret cs.
Proof. intros [Hcy Hir]; destruct instret; simpl; symmetry; assumption. Qed.

Definition machine_counter_read_source_insn instret rd immediate clear : Instr :=
  let op := machine_trap_csr_read_source_op clear in
  if immediate : bool then I_CSRImm op rd rvc_x0 (scalar_machine_counter_addr instret)
  else I_CSRReg op rd rvc_x0 (scalar_machine_counter_addr instret).

Definition machine_counter_read_insn instret rd immediate clear :=
  sail_csr_decoded (scalar_machine_counter_addr instret) rvc_x0 rd immediate (machine_trap_csr_read_op clear).

Definition machine_counter_read_word instret rd immediate clear :=
  encode_csr_raw (scalar_machine_counter_addr instret) rvc_x0 rd immediate (machine_trap_csr_read_op clear).

Local Lemma scalar_machine_counter_check_read instret :
  Sail.check_CSR_result (scalar_machine_counter_addr instret) ST.Machine ST.CSRRead =
    ST.returnM (ST.CSR_Check_OK tt).
Proof. destruct instret; vm_compute; reflexivity. Qed.

Theorem sail_read_machine_counter_exact fallback s instret :
  exists tr, sail_run (with_registers fallback) (Sail.read_CSR (scalar_machine_counter_addr instret))
    s (scalar_machine_counter_lookup instret s) s tr.
Proof.
  destruct instret.
  - change (exists tr, sail_run (with_registers fallback)
      (ST.Defs.bind (ST.Defs.read_reg sail_minstret_reg)
        (fun w : mword 64 => ST.returnM (subrange_vec_dec w (Sail.xlen - 1) 0)))
      s (ST.register_lookup sail_minstret_reg s) s tr).
    destruct (SailPostlude.sail_read_reg_runs fallback s sail_minstret_reg) as (tr & Hr).
    exists (tr ++ [])%list.
    eapply sail_run_bind; [exact Hr |].
    cbn beta. rewrite CsrEquiv_TrapCsrs.slice_full64_xlen. constructor.
  - change (exists tr, sail_run (with_registers fallback)
      (ST.Defs.bind (ST.Defs.read_reg sail_mcycle_reg)
        (fun w : mword 64 => ST.returnM (subrange_vec_dec w (Sail.xlen - 1) 0)))
      s (ST.register_lookup sail_mcycle_reg s) s tr).
    destruct (SailPostlude.sail_read_reg_runs fallback s sail_mcycle_reg) as (tr & Hr).
    exists (tr ++ [])%list.
    eapply sail_run_bind; [exact Hr |].
    cbn beta. rewrite CsrEquiv_TrapCsrs.slice_full64_xlen. constructor.
Qed.

Local Lemma machine_counter_doCSR_read_runs fallback s instret rd op src :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_machine_counter_addr instret) src (ST.Regidx rd) op ST.CSRRead)
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (scalar_machine_counter_lookup instret s)) tr.
Proof.
  intro Hpriv.
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as [tp Hp].
  destruct (sail_read_machine_counter_exact fallback s instret) as [tr Hr].
  destruct (sail_wX_bits_runs fallback s rd (scalar_machine_counter_lookup instret s)) as [tw Hw].
  exists (tp ++ tp ++ tr ++ tw ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv, scalar_machine_counter_check_read, bind_returnM_m.
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  rewrite ext_check_CSR_true, sail_not_true.
  assert (H344 : @eq_vec 12 (scalar_machine_counter_addr instret)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false)
    by (destruct instret; reflexivity).
  assert (H144 : @eq_vec 12 (scalar_machine_counter_addr instret)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false)
    by (destruct instret; reflexivity).
  cbn beta iota zeta. rewrite H344, H144.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hr |].
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |]. constructor.
Qed.

Theorem sail_execute_machine_counter_read fallback s instret rd immediate clear :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (machine_counter_read_insn instret rd immediate clear))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (scalar_machine_counter_lookup instret s)) tr.
Proof.
  intro Hpriv. unfold machine_counter_read_insn, machine_trap_csr_read_op, sail_csr_decoded.
  destruct immediate.
  - destruct (machine_counter_doCSR_read_runs fallback s instret rd
      (if clear then ST.CSRRC else ST.CSRRS) (@Sail.zero_extend' 5 64 rvc_x0) Hpriv) as [tr Hrun].
    destruct clear;
      [exact (execute_csr_imm_from_doCSR fallback s (scalar_machine_counter_addr instret) rvc_x0 rd ST.CSRRC _ tr Hrun)
      |exact (execute_csr_imm_from_doCSR fallback s (scalar_machine_counter_addr instret) rvc_x0 rd ST.CSRRS _ tr Hrun)].
  - destruct (machine_counter_doCSR_read_runs fallback s instret rd
      (if clear then ST.CSRRC else ST.CSRRS) (sail_xread s rvc_x0) Hpriv) as [tr Hrun].
    destruct clear;
      [exact (execute_csr_reg_from_doCSR fallback s (scalar_machine_counter_addr instret) rvc_x0 rd ST.CSRRC _ tr Hrun)
      |exact (execute_csr_reg_from_doCSR fallback s (scalar_machine_counter_addr instret) rvc_x0 rd ST.CSRRS _ tr Hrun)].
Qed.

Theorem machine_counter_read_source_retires `{FloatOps} cfg irqs mtime h txns raw tlb ic
    instret rd immediate clear :
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (machine_counter_read_source_insn instret rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (scalar_machine_counter_value instret (hart_csr h)))
      (bv_add_Z (hart_pc h) 4)).
Proof.
  intros Hpriv Hwait Hnone Hfetch.
  replace (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (scalar_machine_counter_value instret (hart_csr h)))
    (bv_add_Z (hart_pc h) 4))
  with (retire_csr_to (hart_csr h) (scalar_machine_counter_addr instret) false
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) (hart_csr h)) rd (scalar_machine_counter_value instret (hart_csr h)))
    (bv_add_Z (hart_pc h) 4)).
  2: { unfold retire_to, retire_csr_to, bump_counters, write_xreg.
       destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  eapply StepUsing_CSR with (op := machine_trap_csr_read_source_op clear)
    (ins := machine_counter_read_source_insn instret rd immediate clear)
    (rd := rd) (src_v := if immediate then zext64 rvc_x0 else read_xreg h rvc_x0)
    (do_write := false) (old_v := scalar_machine_counter_value instret (hart_csr h)) (cs' := hart_csr h).
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold machine_counter_read_source_insn, machine_trap_csr_read_source_op.
    destruct immediate, clear; [right | right | left | left]; exists rvc_x0; repeat split.
  - destruct instret, clear; rewrite Hpriv; reflexivity.
  - destruct instret, clear, immediate; reflexivity.
Qed.

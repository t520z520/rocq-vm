(** * Machine reads of mstatus through the four zero-source CSR encodings *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge ClockBridge
  CsrExecCore CsrComposition CsrEquiv_PlainRw CsrEquiv_TrapCsrs CsrEquiv_DecodeMscratch.

From RocqVMProofs.SailEquiv Require Import CsrEquiv_Mstatus ScalarAccessMachineTrapCsrRead
  PrivEquiv_MretSret ScalarAccessMieGeneralMask.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition machine_mstatus_read_profile (word : word64) : Prop :=
  bv_bit word 24 = false /\ mstatus_sync_sd word = word.

Definition scalar_mstatus_lookup s : word64 :=
  mstatus_sync_sd (ST.register_lookup mstatus_reg s).

Local Lemma scalar_mstatus_read_value_agrees word :
  machine_mstatus_read_profile word ->
  mstatus_read_val word = mstatus_sync_sd word.
Proof.
  intros [Hsdt Hsd]. rewrite Hsd.
  unfold mstatus_read_val. rewrite update_slice_eq_bv_set_field by lia.
  apply bv64_eq_by_testbit. intros j Hj.
  rewrite ScalarAccessMieGeneralMask.mie_update_bit by lia.
  destruct (N.eqb_spec j 24) as [->|Hother]; [symmetry; exact Hsdt | reflexivity].
Qed.

Local Lemma scalar_mstatus_read_runs fallback s :
  machine_mstatus_read_profile (ST.register_lookup mstatus_reg s) ->
  exists tr, sail_run (with_registers fallback) (Sail.read_CSR mstatus_addr) s
    (scalar_mstatus_lookup s) s tr.
Proof.
  intro Hprofile.
  destruct (sail_read_mstatus_exact fallback s) as (tr & Hrun).
  rewrite slice_full64, scalar_mstatus_read_value_agrees in Hrun by exact Hprofile.
  exists tr. exact Hrun.
Qed.

Definition machine_mstatus_read_source_insn rd immediate clear : Instr :=
  let op := machine_trap_csr_read_source_op clear in
  if immediate : bool then I_CSRImm op rd rvc_x0 mstatus_addr
  else I_CSRReg op rd rvc_x0 mstatus_addr.

Definition machine_mstatus_read_insn rd immediate clear :=
  sail_csr_decoded mstatus_addr rvc_x0 rd immediate (machine_trap_csr_read_op clear).

Definition machine_mstatus_read_word rd immediate clear :=
  encode_csr_raw mstatus_addr rvc_x0 rd immediate (machine_trap_csr_read_op clear).

Local Lemma machine_mstatus_addr_not_mip :
  @eq_vec 12 mstatus_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false.
Proof. reflexivity. Qed.

Local Lemma machine_mstatus_addr_not_sip :
  @eq_vec 12 mstatus_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false.
Proof. reflexivity. Qed.

Local Lemma machine_mstatus_check_runs fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result mstatus_addr ST.Machine ST.CSRRead) s (ST.CSR_Check_OK tt) s tr.
Proof.
  apply check_CSR_result_trap_always_ok_runs.
  vm_compute; reflexivity.
Qed.

Local Lemma machine_mstatus_doCSR_read_runs fallback s rd op src :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  machine_mstatus_read_profile (ST.register_lookup mstatus_reg s) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR mstatus_addr src (ST.Regidx rd) op ST.CSRRead)
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (scalar_mstatus_lookup s)) tr.
Proof.
  intros Hpriv Hprofile.
  destruct (machine_mstatus_check_runs fallback s) as [tc Hc].
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as [tp Hp].
  destruct (scalar_mstatus_read_runs fallback s Hprofile) as [tr Hr].
  destruct (sail_wX_bits_runs fallback s rd (scalar_mstatus_lookup s)) as [tw Hw].
  exists (tp ++ tc ++ tp ++ tr ++ tw ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  eapply sail_run_bind; [exact Hc |].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  rewrite ext_check_CSR_true, sail_not_true.
  cbn beta iota zeta. rewrite machine_mstatus_addr_not_mip, machine_mstatus_addr_not_sip.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hr |].
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |]. constructor.
Qed.

Theorem sail_execute_machine_mstatus_read fallback s rd immediate clear :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  machine_mstatus_read_profile (ST.register_lookup mstatus_reg s) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (machine_mstatus_read_insn rd immediate clear))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (scalar_mstatus_lookup s)) tr.
Proof.
  intros Hpriv Hprofile. unfold machine_mstatus_read_insn, machine_trap_csr_read_op, sail_csr_decoded.
  destruct immediate.
  - destruct (machine_mstatus_doCSR_read_runs fallback s rd
      (if clear then ST.CSRRC else ST.CSRRS) (@Sail.zero_extend' 5 64 rvc_x0) Hpriv Hprofile) as [tr Hrun].
    destruct clear;
      [exact (execute_csr_imm_from_doCSR fallback s mstatus_addr rvc_x0 rd ST.CSRRC _ tr Hrun)
      |exact (execute_csr_imm_from_doCSR fallback s mstatus_addr rvc_x0 rd ST.CSRRS _ tr Hrun)].
  - destruct (machine_mstatus_doCSR_read_runs fallback s rd
      (if clear then ST.CSRRC else ST.CSRRS) (sail_xread s rvc_x0) Hpriv Hprofile) as [tr Hrun].
    destruct clear;
      [exact (execute_csr_reg_from_doCSR fallback s mstatus_addr rvc_x0 rd ST.CSRRC _ tr Hrun)
      |exact (execute_csr_reg_from_doCSR fallback s mstatus_addr rvc_x0 rd ST.CSRRS _ tr Hrun)].
Qed.

Theorem machine_mstatus_read_source_retires `{FloatOps} cfg irqs mtime h txns raw tlb ic
    rd immediate clear :
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (machine_mstatus_read_source_insn rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (mstatus_sync_sd (csr_mstatus (hart_csr h))))
      (bv_add_Z (hart_pc h) 4)).
Proof.
  intros Hpriv Hwait Hnone Hfetch.
  replace (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (mstatus_sync_sd (csr_mstatus (hart_csr h))))
    (bv_add_Z (hart_pc h) 4))
  with (retire_csr_to (hart_csr h) mstatus_addr false
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) (hart_csr h)) rd (mstatus_sync_sd (csr_mstatus (hart_csr h))))
    (bv_add_Z (hart_pc h) 4)).
  2: { unfold retire_to, retire_csr_to, bump_counters, write_xreg.
       destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  eapply StepUsing_CSR with (op := machine_trap_csr_read_source_op clear)
    (ins := machine_mstatus_read_source_insn rd immediate clear)
    (rd := rd) (src_v := if immediate then zext64 rvc_x0 else read_xreg h rvc_x0)
    (do_write := false) (old_v := mstatus_sync_sd (csr_mstatus (hart_csr h))) (cs' := hart_csr h).
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold machine_mstatus_read_source_insn, machine_trap_csr_read_source_op.
    destruct immediate, clear; [right | right | left | left]; exists rvc_x0; repeat split.
  - destruct clear; rewrite Hpriv; reflexivity.
  - destruct clear, immediate; reflexivity.
Qed.

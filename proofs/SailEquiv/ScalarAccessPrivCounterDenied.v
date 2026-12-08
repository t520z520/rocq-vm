
(** * Privilege-denied counter control and machine counter reads *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge ClockBridge
  CsrExecCore CsrComposition CsrEquiv_PlainRw CsrEquiv_TrapCsrs CsrEquiv_DecodeMscratch
  ScalarAccessMachineTrapCsrRead HartStateEquiv MachineRegisterEquiv SailIrqUpdate AmoEquiv_Op
  BExtEquiv_ZbbUnary ScalarAccessMachineCounterRead ScalarAccessMachineMcountinhibitRead
  ScalarAccessMachineCounterenRead ScalarAccessCsrDecodeComplete ScalarAccessCsrDecodeSymbolicComplete
  ScalarAccessPmaRangeComposition SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Inductive PrivilegedCounterCSR :=
| PrivCounterMcycle
| PrivCounterMinstret
| PrivCounterMcountinhibit
| PrivCounterMcounteren
| PrivCounterScounteren.

Definition scalar_priv_counter_addr target : csr_addr :=
  match target with
  | PrivCounterMcycle => scalar_machine_counter_addr false
  | PrivCounterMinstret => scalar_machine_counter_addr true
  | PrivCounterMcountinhibit => scalar_mcountinhibit_addr
  | PrivCounterMcounteren => machine_counteren_read_addr false
  | PrivCounterScounteren => machine_counteren_read_addr true
  end.

Definition scalar_priv_counter_denied target priv : Prop :=
  match target with
  | PrivCounterScounteren => priv = PrivU
  | _ => priv <> PrivM
  end.

Definition scalar_priv_counter_read_source_insn target rd immediate clear : Instr :=
  let op := machine_trap_csr_read_source_op clear in
  if immediate : bool then I_CSRImm op rd rvc_x0 (scalar_priv_counter_addr target)
  else I_CSRReg op rd rvc_x0 (scalar_priv_counter_addr target).

Definition scalar_priv_counter_read_insn target rd immediate clear :=
  sail_csr_decoded (scalar_priv_counter_addr target) rvc_x0 rd immediate
    (machine_trap_csr_read_op clear).

Definition scalar_priv_counter_read_word target rd immediate clear :=
  encode_csr_raw (scalar_priv_counter_addr target) rvc_x0 rd immediate
    (machine_trap_csr_read_op clear).

Lemma scalar_priv_counter_read_decode_iff word target rd immediate clear :
  decode32 word = Some (scalar_priv_counter_read_source_insn target rd immediate clear) <->
  word = scalar_priv_counter_read_word target rd immediate clear.
Proof.
  set (addr := scalar_priv_counter_addr target).
  set (op := machine_trap_csr_read_op clear).
  assert (Hsource : scalar_priv_counter_read_source_insn target rd immediate clear =
    if immediate then I_CSRImm (vm_csrop op) rd rvc_x0 addr else I_CSRReg (vm_csrop op) rd rvc_x0 addr).
  { destruct immediate, clear; reflexivity. }
  rewrite Hsource.
  destruct immediate.
  - change (decode32 word = Some (I_CSRImm (vm_csrop op) rd rvc_x0 addr) <->
      word = encode_csr_imm addr rvc_x0 rd op).
    split; [apply scalar_decoded_csrimm_is_encoded | intros ->; apply vm_decode_csr_imm].
  - change (decode32 word = Some (I_CSRReg (vm_csrop op) rd rvc_x0 addr) <->
      word = encode_csr_reg addr rvc_x0 rd op).
    split; [apply scalar_decoded_csrreg_is_encoded | intros ->; apply vm_decode_csr_reg].
Qed.

Lemma sail_decode_priv_counter_read_exact target rd immediate clear :
  Sail.ext_decode (scalar_priv_counter_read_word target rd immediate clear) =
    ST.returnM (scalar_priv_counter_read_insn target rd immediate clear).
Proof. apply scalar_sail_decode_csr_symbolic. Qed.

Lemma scalar_priv_counter_csr_read_denied cfg cs priv irqs mtime target :
  scalar_priv_counter_denied target priv ->
  csr_read cfg cs priv irqs mtime (scalar_priv_counter_addr target) = None.
Proof.
  destruct target, priv; cbn [scalar_priv_counter_denied]; intro Hdenied;
    try discriminate; try solve [exfalso; exact (Hdenied eq_refl)]; reflexivity.
Qed.

Lemma sail_priv_counter_check_denied target priv :
  scalar_priv_counter_denied target priv ->
  Sail.check_CSR_result (scalar_priv_counter_addr target)
    (sail_privilege_of priv) ST.CSRRead = ST.returnM (ST.CSR_Illegal tt).
Proof.
  destruct target, priv; cbn [scalar_priv_counter_denied]; intro Hdenied;
    try discriminate; try solve [exfalso; exact (Hdenied eq_refl)]; vm_compute; reflexivity.
Qed.

Theorem scalar_priv_counter_read_source_traps `{FloatOps} cfg irqs mtime h txns raw tlb ic
    target rd immediate clear :
  scalar_priv_counter_denied target (hart_priv h) ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (scalar_priv_counter_read_source_insn target rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HTrap false (exception_code ExcIllegalInstr) (zext64 raw), HBus txns)
    (apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code ExcIllegalInstr) (zext64 raw)).
Proof.
  intros Hdenied Hwait Hnone Hfetch.
  eapply StepUsing_CSRFault with (op := machine_trap_csr_read_source_op clear)
    (ins := scalar_priv_counter_read_source_insn target rd immediate clear)
    (rd := rd) (src_v := if immediate then zext64 rvc_x0 else read_xreg h rvc_x0)
    (do_write := false).
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold scalar_priv_counter_read_source_insn, machine_trap_csr_read_source_op.
    destruct immediate, clear; [right | right | left | left]; exists rvc_x0; repeat split.
  - left. split; [destruct clear; reflexivity |].
    now apply scalar_priv_counter_csr_read_denied.
Qed.

Local Lemma scalar_priv_counter_doCSR_denied fallback s h target rd op src :
  R_hart h s ->
  scalar_priv_counter_denied target (hart_priv h) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_priv_counter_addr target) src (ST.Regidx rd) op ST.CSRRead)
    s (ST.Illegal_Instruction tt) s tr.
Proof.
  intros Hrel Hdenied.
  pose proof (R_hart_privilege _ _ Hrel) as Hpriv.
  change (ST.register_lookup sail_priv_reg s = sail_privilege_of (hart_priv h)) in Hpriv.
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as (tp & Hp).
  exists (tp ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  rewrite sail_priv_counter_check_denied by exact Hdenied.
  rewrite bind_returnM_m. constructor.
Qed.

Theorem sail_execute_priv_counter_denied fallback s h target rd immediate clear :
  R_hart h s ->
  scalar_priv_counter_denied target (hart_priv h) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (scalar_priv_counter_read_insn target rd immediate clear))
    s (ST.Illegal_Instruction tt) s tr.
Proof.
  intros Hrel Hdenied.
  unfold scalar_priv_counter_read_insn, machine_trap_csr_read_op, sail_csr_decoded.
  destruct immediate.
  - rewrite execute_csr_imm_shape, execute_CSRImm_shape.
    destruct (scalar_priv_counter_doCSR_denied fallback s h target rd
      (if clear then ST.CSRRC else ST.CSRRS) (@Sail.zero_extend' 5 64 rvc_x0) Hrel Hdenied)
      as (tr & Hr).
    destruct clear; exists tr; exact Hr.
  - rewrite execute_csr_reg_shape, execute_CSRReg_shape.
    destruct (sail_rX_bits_runs fallback s rvc_x0) as (tx & Hx).
    destruct (scalar_priv_counter_doCSR_denied fallback s h target rd
      (if clear then ST.CSRRC else ST.CSRRS) (sail_xread s rvc_x0) Hrel Hdenied)
      as (tr & Hr).
    destruct clear.
    all: exists (tx ++ tr)%list.
    all: eapply sail_run_bind; [exact Hx | exact Hr].
Qed.


Corollary sail_execute_priv_counter_denied_physical board mem s h target rd immediate clear :
  R_hart h s ->
  scalar_priv_counter_denied target (hart_priv h) ->
  exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (scalar_priv_counter_read_insn target rd immediate clear))
    (s, mem) (ST.Illegal_Instruction tt) (s, mem) tr.
Proof.
  intros Hrel Hdenied.
  destruct (sail_execute_priv_counter_denied reject_effects s h target rd immediate clear
    Hrel Hdenied) as (tr & Hr).
  exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.


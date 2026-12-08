(** * Privilege-denied access to the configured PMP CSRs *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge
  CsrExecCore CsrComposition CsrEquiv_PlainRw CsrEquiv_DecodeMscratch SailIrqUpdate HartStateEquiv ClockBridge
  MachineRegisterEquiv ScalarAccessMachineStatusWriteHart
  ScalarAccessCsrDecodeComplete ScalarAccessCsrDecodeSymbolicComplete
  ScalarAccessPmpcfgCsrWrite ScalarAccessPmpaddrIndexedCsr
  ScalarAccessPmaRangeComposition SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Inductive PrivilegedPmpCSR :=
| PrivPmpCfg (second : bool)
| PrivPmpAddr (index : nat).

Definition scalar_priv_pmp_addr target : csr_addr :=
  match target with
  | PrivPmpCfg second => scalar_pmpcfg_csr_addr second
  | PrivPmpAddr index => scalar_pmpaddr_indexed_csr index
  end.

Definition scalar_priv_pmp_denied target priv : Prop :=
  priv <> PrivM /\
  match target with
  | PrivPmpCfg _ => True
  | PrivPmpAddr index => (index < 16)%nat
  end.

Definition scalar_priv_pmp_source_insn target operand rd immediate op : Instr :=
  let addr := scalar_priv_pmp_addr target in
  if immediate : bool then I_CSRImm (vm_csrop op) rd operand addr
  else I_CSRReg (vm_csrop op) rd operand addr.

Definition scalar_priv_pmp_insn target operand rd immediate op :=
  sail_csr_decoded (scalar_priv_pmp_addr target) operand rd immediate op.

Definition scalar_priv_pmp_word target operand rd immediate op :=
  encode_csr_raw (scalar_priv_pmp_addr target) operand rd immediate op.

Lemma scalar_priv_pmp_decode_iff word target operand rd immediate op :
  decode32 word = Some (scalar_priv_pmp_source_insn target operand rd immediate op) <->
  word = scalar_priv_pmp_word target operand rd immediate op.
Proof.
  destruct immediate.
  - change (decode32 word = Some (I_CSRImm (vm_csrop op) rd operand (scalar_priv_pmp_addr target)) <->
      word = encode_csr_imm (scalar_priv_pmp_addr target) operand rd op).
    split; [apply scalar_decoded_csrimm_is_encoded | intros ->; apply vm_decode_csr_imm].
  - change (decode32 word = Some (I_CSRReg (vm_csrop op) rd operand (scalar_priv_pmp_addr target)) <->
      word = encode_csr_reg (scalar_priv_pmp_addr target) operand rd op).
    split; [apply scalar_decoded_csrreg_is_encoded | intros ->; apply vm_decode_csr_reg].
Qed.

Lemma sail_decode_priv_pmp_exact target operand rd immediate op :
  Sail.ext_decode (scalar_priv_pmp_word target operand rd immediate op) =
    ST.returnM (scalar_priv_pmp_insn target operand rd immediate op).
Proof. apply scalar_sail_decode_csr_symbolic. Qed.

Lemma scalar_priv_pmp_csr_read_denied cfg cs priv irqs mtime target :
  scalar_priv_pmp_denied target priv ->
  csr_read cfg cs priv irqs mtime (scalar_priv_pmp_addr target) = None.
Proof.
  intros [Hpriv Htarget].
  destruct priv; try contradiction; destruct target as [second|index].
  all: try solve [destruct second; reflexivity].
  all: cbn [scalar_priv_pmp_denied] in Htarget.
  all: do 16 (destruct index as [|index]; [reflexivity|]).
  all: lia.
Qed.

Lemma scalar_priv_pmp_csr_write_denied cs priv target value :
  scalar_priv_pmp_denied target priv ->
  csr_write cs priv (scalar_priv_pmp_addr target) value = None.
Proof.
  intros [Hpriv Htarget].
  destruct priv; try contradiction; destruct target as [second|index].
  all: try solve [destruct second; reflexivity].
  all: cbn [scalar_priv_pmp_denied] in Htarget.
  all: do 16 (destruct index as [|index]; [reflexivity|]).
  all: lia.
Qed.

Lemma sail_priv_pmp_check_denied target priv access :
  scalar_priv_pmp_denied target priv ->
  Sail.check_CSR_result (scalar_priv_pmp_addr target)
    (sail_privilege_of priv) access = ST.returnM (ST.CSR_Illegal tt).
Proof.
  intros [Hpriv Htarget].
  destruct priv; try contradiction; destruct target as [second|index].
  all: try solve [destruct second, access; vm_compute; reflexivity].
  all: cbn [scalar_priv_pmp_denied] in Htarget.
  all: do 16 (destruct index as [|index]; [destruct access; vm_compute; reflexivity|]).
  all: lia.
Qed.

Theorem scalar_priv_pmp_source_traps `{FloatOps} cfg irqs mtime h txns raw tlb ic
    target operand rd immediate op :
  scalar_priv_pmp_denied target (hart_priv h) ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns
    (FetchOk 4 raw (Some (scalar_priv_pmp_source_insn target operand rd immediate op)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HTrap false (exception_code ExcIllegalInstr) (zext64 raw), HBus txns)
    (apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code ExcIllegalInstr) (zext64 raw)).
Proof.
  intros Hdenied Hwait Hnone Hfetch.
  eapply StepUsing_CSRFault with (op := vm_csrop op)
    (ins := scalar_priv_pmp_source_insn target operand rd immediate op)
    (rd := rd) (csr := scalar_priv_pmp_addr target)
    (src_v := scalar_status_operand h immediate operand)
    (do_write := match vm_csrop op with
      | CsrRW => true
      | _ => negb (bool_decide (bv_unsigned operand = 0))
      end).
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - destruct immediate; [right | left]; exists operand; repeat split.
  - pose proof (scalar_priv_pmp_csr_read_denied cfg (hart_csr h) (hart_priv h) irqs mtime target Hdenied) as Hread.
    destruct op; cbn [vm_csrop]; try solve [left; exact (conj eq_refl Hread)].
    destruct (bool_decide (bv_unsigned rd = 0)).
    + right. split; [reflexivity|]. exists (Z_to_bv 64 0).
      split; [reflexivity|]. now apply scalar_priv_pmp_csr_write_denied.
    + left. exact (conj eq_refl Hread).
Qed.

Local Lemma scalar_priv_pmp_doCSR_denied fallback s h target rd op src access :
  R_hart h s ->
  scalar_priv_pmp_denied target (hart_priv h) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_priv_pmp_addr target) src (ST.Regidx rd) op access)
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
  rewrite sail_priv_pmp_check_denied by exact Hdenied.
  rewrite bind_returnM_m. constructor.
Qed.

Theorem sail_execute_priv_pmp_denied fallback s h target operand rd immediate op :
  R_hart h s ->
  scalar_priv_pmp_denied target (hart_priv h) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (scalar_priv_pmp_insn target operand rd immediate op))
    s (ST.Illegal_Instruction tt) s tr.
Proof.
  intros Hrel Hdenied.
  unfold scalar_priv_pmp_insn, sail_csr_decoded.
  destruct immediate.
  - rewrite execute_csr_imm_shape, execute_CSRImm_shape.
    exact (scalar_priv_pmp_doCSR_denied fallback s h target rd op _ _ Hrel Hdenied).
  - rewrite execute_csr_reg_shape, execute_CSRReg_shape.
    destruct (sail_rX_bits_runs fallback s operand) as (tx & Hx).
    destruct (scalar_priv_pmp_doCSR_denied fallback s h target rd op (sail_xread s operand)
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg)
        (Instances.generic_eq (ST.Regidx operand) Sail.zreg)) Hrel Hdenied) as (tr & Hr).
    exists (tx ++ tr)%list.
    eapply sail_run_bind; [exact Hx | exact Hr].
Qed.

Corollary sail_execute_priv_pmp_denied_physical board mem s h target operand rd immediate op :
  R_hart h s ->
  scalar_priv_pmp_denied target (hart_priv h) ->
  exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (scalar_priv_pmp_insn target operand rd immediate op))
    (s, mem) (ST.Illegal_Instruction tt) (s, mem) tr.
Proof.
  intros Hrel Hdenied.
  destruct (sail_execute_priv_pmp_denied reject_effects s h target operand rd immediate op
    Hrel Hdenied) as (tr & Hr).
  exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.

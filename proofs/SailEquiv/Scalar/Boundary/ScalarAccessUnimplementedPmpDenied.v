(** * Rejected access to unimplemented PMP CSRs in the RV64 board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge
  CsrExecCore CsrComposition CsrEquiv_PlainRw CsrEquiv_DecodeMscratch SailIrqUpdate HartStateEquiv ClockBridge
  MachineRegisterEquiv ScalarAccessMachineStatusWriteHart
  ScalarAccessCsrDecodeComplete ScalarAccessCsrDecodeSymbolicComplete
  ScalarAccessPmpaddrIndexedCsr
  ScalarAccessPmaRangeComposition SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Inductive UnimplementedPmpCSR :=
| UnimplementedPmpCfg (index : nat)
| UnimplementedPmpAddr (index : nat).

Definition scalar_unimplemented_pmp_addr target : csr_addr :=
  match target with
  | UnimplementedPmpCfg index => Z_to_bv 12 (0x3a0 + Z.of_nat index)
  | UnimplementedPmpAddr index => scalar_pmpaddr_indexed_csr index
  end.

Definition scalar_unimplemented_pmp_target target : Prop :=
  match target with
  | UnimplementedPmpCfg index => (index < 16 /\ index <> 0 /\ index <> 2)%nat
  | UnimplementedPmpAddr index => (16 <= index < 64)%nat
  end.

Local Ltac check_unimplemented_pmp_indices target Htarget validate :=
  destruct target as [index|index];
  cbn [scalar_unimplemented_pmp_target] in Htarget;
  [ do 16 (destruct index as [|index]; [first [validate | lia] |]); lia
  | do 16 (destruct index as [|index]; [lia |]);
    do 48 (destruct index as [|index]; [validate |]); lia ].

Definition scalar_unimplemented_pmp_source_insn target operand rd immediate op : Instr :=
  let addr := scalar_unimplemented_pmp_addr target in
  if immediate : bool then I_CSRImm (vm_csrop op) rd operand addr
  else I_CSRReg (vm_csrop op) rd operand addr.

Definition scalar_unimplemented_pmp_insn target operand rd immediate op :=
  sail_csr_decoded (scalar_unimplemented_pmp_addr target) operand rd immediate op.

Definition scalar_unimplemented_pmp_word target operand rd immediate op :=
  encode_csr_raw (scalar_unimplemented_pmp_addr target) operand rd immediate op.

Lemma scalar_unimplemented_pmp_decode_iff word target operand rd immediate op :
  decode32 word = Some (scalar_unimplemented_pmp_source_insn target operand rd immediate op) <->
  word = scalar_unimplemented_pmp_word target operand rd immediate op.
Proof.
  destruct immediate.
  - change (decode32 word = Some (I_CSRImm (vm_csrop op) rd operand (scalar_unimplemented_pmp_addr target)) <->
      word = encode_csr_imm (scalar_unimplemented_pmp_addr target) operand rd op).
    split; [apply scalar_decoded_csrimm_is_encoded | intros ->; apply vm_decode_csr_imm].
  - change (decode32 word = Some (I_CSRReg (vm_csrop op) rd operand (scalar_unimplemented_pmp_addr target)) <->
      word = encode_csr_reg (scalar_unimplemented_pmp_addr target) operand rd op).
    split; [apply scalar_decoded_csrreg_is_encoded | intros ->; apply vm_decode_csr_reg].
Qed.

Lemma sail_decode_unimplemented_pmp_exact target operand rd immediate op :
  Sail.ext_decode (scalar_unimplemented_pmp_word target operand rd immediate op) =
    ST.returnM (scalar_unimplemented_pmp_insn target operand rd immediate op).
Proof. apply scalar_sail_decode_csr_symbolic. Qed.

Lemma scalar_unimplemented_pmp_csr_read_denied cfg cs priv irqs mtime target :
  scalar_unimplemented_pmp_target target ->
  csr_read cfg cs priv irqs mtime (scalar_unimplemented_pmp_addr target) = None.
Proof.
  intro Htarget.
  check_unimplemented_pmp_indices target Htarget ltac:(destruct priv; reflexivity).
Qed.

Lemma scalar_unimplemented_pmp_csr_write_denied cs priv target value :
  scalar_unimplemented_pmp_target target ->
  csr_write cs priv (scalar_unimplemented_pmp_addr target) value = None.
Proof.
  intro Htarget.
  check_unimplemented_pmp_indices target Htarget ltac:(destruct priv; reflexivity).
Qed.

Lemma sail_unimplemented_pmp_check_denied target priv access :
  scalar_unimplemented_pmp_target target ->
  Sail.check_CSR_result (scalar_unimplemented_pmp_addr target)
    (sail_privilege_of priv) access = ST.returnM (ST.CSR_Illegal tt).
Proof.
  intro Htarget.
  check_unimplemented_pmp_indices target Htarget ltac:(destruct priv, access; vm_compute; reflexivity).
Qed.

Theorem scalar_unimplemented_pmp_source_traps `{FloatOps} cfg irqs mtime h txns raw tlb ic
    target operand rd immediate op :
  scalar_unimplemented_pmp_target target ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns
    (FetchOk 4 raw (Some (scalar_unimplemented_pmp_source_insn target operand rd immediate op)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HTrap false (exception_code ExcIllegalInstr) (zext64 raw), HBus txns)
    (apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code ExcIllegalInstr) (zext64 raw)).
Proof.
  intros Hdenied Hwait Hnone Hfetch.
  eapply StepUsing_CSRFault with (op := vm_csrop op)
    (ins := scalar_unimplemented_pmp_source_insn target operand rd immediate op)
    (rd := rd) (csr := scalar_unimplemented_pmp_addr target)
    (src_v := scalar_status_operand h immediate operand)
    (do_write := match vm_csrop op with
      | CsrRW => true
      | _ => negb (bool_decide (bv_unsigned operand = 0))
      end).
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - destruct immediate; [right | left]; exists operand; repeat split.
  - pose proof (scalar_unimplemented_pmp_csr_read_denied cfg (hart_csr h) (hart_priv h) irqs mtime target Hdenied) as Hread.
    destruct op; cbn [vm_csrop]; try solve [left; exact (conj eq_refl Hread)].
    destruct (bool_decide (bv_unsigned rd = 0)).
    + right. split; [reflexivity|]. exists (Z_to_bv 64 0).
      split; [reflexivity|]. now apply scalar_unimplemented_pmp_csr_write_denied.
    + left. exact (conj eq_refl Hread).
Qed.

Local Lemma scalar_unimplemented_pmp_doCSR_denied fallback s h target rd op src access :
  R_hart h s ->
  scalar_unimplemented_pmp_target target ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_unimplemented_pmp_addr target) src (ST.Regidx rd) op access)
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
  rewrite sail_unimplemented_pmp_check_denied by exact Hdenied.
  rewrite bind_returnM_m. constructor.
Qed.

Theorem sail_execute_unimplemented_pmp_denied fallback s h target operand rd immediate op :
  R_hart h s ->
  scalar_unimplemented_pmp_target target ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (scalar_unimplemented_pmp_insn target operand rd immediate op))
    s (ST.Illegal_Instruction tt) s tr.
Proof.
  intros Hrel Hdenied.
  unfold scalar_unimplemented_pmp_insn, sail_csr_decoded.
  destruct immediate.
  - rewrite execute_csr_imm_shape, execute_CSRImm_shape.
    exact (scalar_unimplemented_pmp_doCSR_denied fallback s h target rd op _ _ Hrel Hdenied).
  - rewrite execute_csr_reg_shape, execute_CSRReg_shape.
    destruct (sail_rX_bits_runs fallback s operand) as (tx & Hx).
    destruct (scalar_unimplemented_pmp_doCSR_denied fallback s h target rd op (sail_xread s operand)
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg)
        (Instances.generic_eq (ST.Regidx operand) Sail.zreg)) Hrel Hdenied) as (tr & Hr).
    exists (tx ++ tr)%list.
    eapply sail_run_bind; [exact Hx | exact Hr].
Qed.

Corollary sail_execute_unimplemented_pmp_denied_physical board mem s h target operand rd immediate op :
  R_hart h s ->
  scalar_unimplemented_pmp_target target ->
  exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (scalar_unimplemented_pmp_insn target operand rd immediate op))
    (s, mem) (ST.Illegal_Instruction tt) (s, mem) tr.
Proof.
  intros Hrel Hdenied.
  destruct (sail_execute_unimplemented_pmp_denied reject_effects s h target operand rd immediate op
    Hrel Hdenied) as (tr & Hr).
  exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.

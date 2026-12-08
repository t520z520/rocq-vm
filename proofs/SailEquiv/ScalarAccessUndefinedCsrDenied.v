(** * Source and generated execution of an unimplemented CSR *)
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

Definition scalar_undefined_csr_source_insn addr operand rd immediate op : Instr :=
  if immediate : bool then I_CSRImm (vm_csrop op) rd operand addr
  else I_CSRReg (vm_csrop op) rd operand addr.

Definition scalar_undefined_csr_insn addr operand rd immediate op :=
  sail_csr_decoded addr operand rd immediate op.

Definition scalar_undefined_csr_word addr operand rd immediate op :=
  encode_csr_raw addr operand rd immediate op.

Lemma scalar_undefined_csr_decode_iff word addr operand rd immediate op :
  decode32 word = Some (scalar_undefined_csr_source_insn addr operand rd immediate op) <->
  word = scalar_undefined_csr_word addr operand rd immediate op.
Proof.
  destruct immediate.
  - change (decode32 word = Some (I_CSRImm (vm_csrop op) rd operand addr) <->
      word = encode_csr_imm addr operand rd op).
    split; [apply scalar_decoded_csrimm_is_encoded | intros ->; apply vm_decode_csr_imm].
  - change (decode32 word = Some (I_CSRReg (vm_csrop op) rd operand addr) <->
      word = encode_csr_reg addr operand rd op).
    split; [apply scalar_decoded_csrreg_is_encoded | intros ->; apply vm_decode_csr_reg].
Qed.

Lemma sail_decode_undefined_csr_exact addr operand rd immediate op :
  Sail.ext_decode (scalar_undefined_csr_word addr operand rd immediate op) =
    ST.returnM (scalar_undefined_csr_insn addr operand rd immediate op).
Proof. apply scalar_sail_decode_csr_symbolic. Qed.

Theorem scalar_undefined_csr_source_traps `{FloatOps} cfg irqs mtime h txns raw tlb ic
    addr operand rd immediate op :
  csr_read cfg (hart_csr h) (hart_priv h) irqs mtime addr = None ->
  (forall value, csr_write (hart_csr h) (hart_priv h) addr value = None) ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns
    (FetchOk 4 raw (Some (scalar_undefined_csr_source_insn addr operand rd immediate op)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HTrap false (exception_code ExcIllegalInstr) (zext64 raw), HBus txns)
    (apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code ExcIllegalInstr) (zext64 raw)).
Proof.
  intros Hread Hwrite Hwait Hnone Hfetch.
  eapply StepUsing_CSRFault with (op := vm_csrop op)
    (ins := scalar_undefined_csr_source_insn addr operand rd immediate op)
    (rd := rd) (csr := addr)
    (src_v := scalar_status_operand h immediate operand)
    (do_write := match vm_csrop op with
      | CsrRW => true
      | _ => negb (bool_decide (bv_unsigned operand = 0))
      end).
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - destruct immediate; [right | left]; exists operand; repeat split.
  - destruct op; cbn [vm_csrop]; try solve [left; exact (conj eq_refl Hread)].
    destruct (bool_decide (bv_unsigned rd = 0)).
    + right. split; [reflexivity|]. exists (Z_to_bv 64 0).
      split; [reflexivity|]. apply Hwrite.
    + left. exact (conj eq_refl Hread).
Qed.

Local Lemma scalar_undefined_csr_doCSR_denied fallback s h addr rd op src access :
  R_hart h s ->
  (forall amode, Sail.check_CSR_result addr (sail_privilege_of (hart_priv h)) amode =
    ST.returnM (ST.CSR_Illegal tt)) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR addr src (ST.Regidx rd) op access)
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
  rewrite Hdenied.
  rewrite bind_returnM_m. constructor.
Qed.

Theorem sail_execute_undefined_csr_denied fallback s h addr operand rd immediate op :
  R_hart h s ->
  (forall amode, Sail.check_CSR_result addr (sail_privilege_of (hart_priv h)) amode =
    ST.returnM (ST.CSR_Illegal tt)) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (scalar_undefined_csr_insn addr operand rd immediate op))
    s (ST.Illegal_Instruction tt) s tr.
Proof.
  intros Hrel Hdenied.
  unfold scalar_undefined_csr_insn, sail_csr_decoded.
  destruct immediate.
  - rewrite execute_csr_imm_shape, execute_CSRImm_shape.
    exact (scalar_undefined_csr_doCSR_denied fallback s h addr rd op _ _ Hrel Hdenied).
  - rewrite execute_csr_reg_shape, execute_CSRReg_shape.
    destruct (sail_rX_bits_runs fallback s operand) as (tx & Hx).
    destruct (scalar_undefined_csr_doCSR_denied fallback s h addr rd op (sail_xread s operand)
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg)
        (Instances.generic_eq (ST.Regidx operand) Sail.zreg)) Hrel Hdenied) as (tr & Hr).
    exists (tx ++ tr)%list.
    eapply sail_run_bind; [exact Hx | exact Hr].
Qed.

Corollary sail_execute_undefined_csr_denied_physical board mem s h addr operand rd immediate op :
  R_hart h s ->
  (forall amode, Sail.check_CSR_result addr (sail_privilege_of (hart_priv h)) amode =
    ST.returnM (ST.CSR_Illegal tt)) ->
  exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (scalar_undefined_csr_insn addr operand rd immediate op))
    (s, mem) (ST.Illegal_Instruction tt) (s, mem) tr.
Proof.
  intros Hrel Hdenied.
  destruct (sail_execute_undefined_csr_denied reject_effects s h addr operand rd immediate op
    Hrel Hdenied) as (tr & Hr).
  exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.

Definition scalar_unimplemented_custom_m_csr : csr_addr := Z_to_bv 12 0x7ff.

Lemma scalar_unimplemented_custom_m_csr_read cfg cs priv irqs mtime :
  csr_read cfg cs priv irqs mtime scalar_unimplemented_custom_m_csr = None.
Proof. destruct priv; reflexivity. Qed.

Lemma scalar_unimplemented_custom_m_csr_write cs priv value :
  csr_write cs priv scalar_unimplemented_custom_m_csr value = None.
Proof. destruct priv; reflexivity. Qed.

Lemma sail_unimplemented_custom_m_csr_denied priv amode :
  Sail.check_CSR_result scalar_unimplemented_custom_m_csr (sail_privilege_of priv) amode =
    ST.returnM (ST.CSR_Illegal tt).
Proof. destruct priv, amode; vm_compute; reflexivity. Qed.

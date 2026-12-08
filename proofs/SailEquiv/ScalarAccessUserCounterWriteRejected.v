
(** * Actual write attempts to read-only cycle, time and instret aliases *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge ClockBridge
  CsrExecCore CsrComposition CsrEquiv_PlainRw CsrEquiv_DecodeMscratch
  HartStateEquiv MachineRegisterEquiv ScalarAccessUserCounterRead ScalarAccessMscratchWriteback
  ScalarAccessCsrDecodeComplete ScalarAccessCsrDecodeSymbolicComplete
  ScalarAccessPmaRangeComposition SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_user_counter_write_attempt (op : ST.csrop) (operand : reg_id) : Prop :=
  op = ST.CSRRW \/ bv_unsigned operand <> 0.

Definition scalar_user_counter_write_source_insn target operand rd immediate op : Instr :=
  let addr := scalar_user_counter_addr target in
  if immediate : bool then I_CSRImm (vm_csrop op) rd operand addr
  else I_CSRReg (vm_csrop op) rd operand addr.

Definition scalar_user_counter_write_sail_insn target operand rd immediate op :=
  sail_csr_decoded (scalar_user_counter_addr target) operand rd immediate op.

Definition scalar_user_counter_write_word target operand rd immediate op :=
  encode_csr_raw (scalar_user_counter_addr target) operand rd immediate op.

Theorem scalar_user_counter_write_decode_iff word target operand rd immediate op :
  decode32 word = Some (scalar_user_counter_write_source_insn target operand rd immediate op) <->
  word = scalar_user_counter_write_word target operand rd immediate op.
Proof.
  set (addr := scalar_user_counter_addr target).
  destruct immediate.
  - change (decode32 word = Some (I_CSRImm (vm_csrop op) rd operand addr) <->
      word = encode_csr_imm addr operand rd op).
    split; [apply scalar_decoded_csrimm_is_encoded | intros ->; apply vm_decode_csr_imm].
  - change (decode32 word = Some (I_CSRReg (vm_csrop op) rd operand addr) <->
      word = encode_csr_reg addr operand rd op).
    split; [apply scalar_decoded_csrreg_is_encoded | intros ->; apply vm_decode_csr_reg].
Qed.

Theorem sail_decode_user_counter_write_exact target operand rd immediate op :
  Sail.ext_decode (scalar_user_counter_write_word target operand rd immediate op) =
    ST.returnM (scalar_user_counter_write_sail_insn target operand rd immediate op).
Proof. apply scalar_sail_decode_csr_symbolic. Qed.

Lemma scalar_user_counter_csr_write_rejected cs priv target value :
  csr_write cs priv (scalar_user_counter_addr target) value = None.
Proof. destruct target; reflexivity. Qed.

Theorem scalar_user_counter_write_source_traps `{FloatOps} cfg irqs mtime h txns raw tlb ic
    target operand rd immediate op :
  scalar_user_counter_write_attempt op operand ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns
    (FetchOk 4 raw (Some (scalar_user_counter_write_source_insn target operand rd immediate op)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HTrap false (exception_code ExcIllegalInstr) (zext64 raw), HBus txns)
    (apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code ExcIllegalInstr) (zext64 raw)).
Proof.
  intros Hattempt Hwait Hnone Hfetch.
  set (addr := scalar_user_counter_addr target).
  set (src := if immediate then zext64 operand else read_xreg h operand).
  assert (Hwrite : match vm_csrop op with
    | CsrRW => true
    | _ => negb (bool_decide (bv_unsigned operand = 0))
    end = true).
  { unfold scalar_user_counter_write_attempt in Hattempt.
    destruct op; [reflexivity | |];
      cbn [vm_csrop]; apply negb_true_iff; apply bool_decide_eq_false;
      destruct Hattempt as [Hbad | Hnz]; [discriminate | exact Hnz | discriminate | exact Hnz]. }
  eapply StepUsing_CSRFault with (op := vm_csrop op) (csr := addr)
    (ins := scalar_user_counter_write_source_insn target operand rd immediate op)
    (rd := rd) (src_v := src) (do_write := true).
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - destruct immediate; [right | left]; exists operand; repeat split; symmetry; exact Hwrite.
  - cbn zeta. set (do_read := match vm_csrop op with
      | CsrRW => negb (bool_decide (bv_unsigned rd = 0))
      | _ => true
      end).
    destruct do_read.
    + destruct (csr_read cfg (hart_csr h) (hart_priv h) irqs mtime addr) as [old|] eqn:Hread.
      * right. split; [reflexivity |]. exists old. split; [reflexivity |].
        apply scalar_user_counter_csr_write_rejected.
      * left. split; reflexivity.
    + right. split; [reflexivity |]. exists (Z_to_bv 64 0). split; [reflexivity |].
      apply scalar_user_counter_csr_write_rejected.
Qed.

Lemma sail_user_counter_check_write_rejected target priv access :
  access <> ST.CSRRead ->
  Sail.check_CSR_result (scalar_user_counter_addr target) (sail_privilege_of priv) access =
    ST.returnM (ST.CSR_Illegal tt).
Proof.
  intro Haccess. destruct access; [contradiction| |];
    destruct target, priv; vm_compute; reflexivity.
Qed.

Local Lemma scalar_user_counter_doCSR_write_rejected fallback s h target rd src op zero :
  R_hart h s ->
  (op = ST.CSRRW \/ zero = false) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_user_counter_addr target) src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s (ST.Illegal_Instruction tt) s tr.
Proof.
  intros Hrel Hwrite.
  pose proof (R_hart_privilege _ _ Hrel) as Hpriv.
  change (ST.register_lookup sail_priv_reg s = sail_privilege_of (hart_priv h)) in Hpriv.
  set (access := Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero).
  assert (Haccess : access <> ST.CSRRead).
  { unfold access. destruct Hwrite as [-> | ->].
    - destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg); discriminate.
    - destruct op; destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg); discriminate. }
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as (tp & Hp).
  exists (tp ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  rewrite sail_user_counter_check_write_rejected by exact Haccess.
  rewrite bind_returnM_m. constructor.
Qed.

Theorem sail_execute_user_counter_write_rejected fallback s h target operand rd immediate op :
  R_hart h s ->
  scalar_user_counter_write_attempt op operand ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (scalar_user_counter_write_sail_insn target operand rd immediate op))
    s (ST.Illegal_Instruction tt) s tr.
Proof.
  intros Hrel Hattempt.
  unfold scalar_user_counter_write_sail_insn, sail_csr_decoded.
  set (zero := bool_decide (bv_unsigned operand = 0)).
  assert (Hwrite : op = ST.CSRRW \/ zero = false).
  { destruct Hattempt as [Hop | Hnz]; [now left | right].
    unfold zero. now apply bool_decide_eq_false. }
  destruct immediate.
  - rewrite execute_csr_imm_shape, execute_CSRImm_shape.
    assert (Htest : @eq_vec 5 operand (Sail.zeros' 5) = zero).
    { unfold zero. apply Bool.eq_true_iff_eq.
      rewrite eq_vec_true_iff, bool_decide_eq_true.
      split; [intros ->; reflexivity | intro Hzero; apply bv_eq; exact Hzero]. }
    rewrite Htest.
    exact (scalar_user_counter_doCSR_write_rejected fallback s h target rd
      (@Sail.zero_extend' 5 64 operand) op zero Hrel Hwrite).
  - rewrite execute_csr_reg_shape, execute_CSRReg_shape.
    assert (Htest : Instances.generic_eq (ST.Regidx operand) Sail.zreg = zero)
      by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero operand).
    destruct (sail_rX_bits_runs fallback s operand) as (tx & Hx).
    destruct (scalar_user_counter_doCSR_write_rejected fallback s h target rd
      (sail_xread s operand) op zero Hrel Hwrite) as (tr & Hr).
    exists (tx ++ tr)%list.
    eapply sail_run_bind; [exact Hx |].
    cbn beta. rewrite Htest. exact Hr.
Qed.

Corollary sail_execute_user_counter_write_rejected_physical board mem s h target operand rd immediate op :
  R_hart h s ->
  scalar_user_counter_write_attempt op operand ->
  exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (scalar_user_counter_write_sail_insn target operand rd immediate op))
    (s, mem) (ST.Illegal_Instruction tt) (s, mem) tr.
Proof.
  intros Hrel Hattempt.
  destruct (sail_execute_user_counter_write_rejected reject_effects s h target operand rd immediate op
    Hrel Hattempt) as (tr & Hr).
  exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.


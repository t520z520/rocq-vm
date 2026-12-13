(** * Slot 16 event safety for typed PMP address CSRRS/CSRRC execution *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR PMP Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  XRegBridge PCBridge ClockBridge FenceEquiv MachineRegisterEquiv CsrExecCore
  CsrEquiv_PlainRw CsrEquiv_TrapCsrs CsrEquiv_SupervisorVecSatp CounterCsrWrite CsrComposition CsrEquiv_DecodeMscratch ScalarAccessLoadState
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  MisaPreservation ScalarAccessMscratchWriteback ScalarAccessPmpcfgCsrWrite ScalarAccessPmpcfgRegisterWrite ScalarAccessPmpcfgCsrRelation
  ScalarAccessPmpcfgWriteBody
  ScalarAccessMachineStatusWriteHart ScalarAccessCauseModify ScalarAccessCauseModifySource
  ScalarAccessPmpcfgPackRelation ScalarAccessCsrDecodeComplete ScalarAccessCsrDecodeSymbolicComplete
  SailRunDeterminism ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessPmpcfgSlot16Trace ScalarAccessPmpcfgCsrrwSlot16Trace.
From RocqVMProofs.SailEquiv Require Import PmpEquivTor ScalarAccessPmpaddrWriteExact
  ScalarAccessPmpaddrIndexedCsr ScalarAccessPmpaddrCsrSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Theorem scalar_doCSR_pmpaddr_modify_slot16_safe_run fallback s index rd src clear (zero : bool) :
  let addr := scalar_pmpaddr_indexed_csr index in
  let old := sail_pmpaddr s (Z.of_nat index) in
  let op := scalar_cause_modify_op clear in
  let value := scalar_cause_modify_value old src clear in
  let changed := if zero then s else scalar_sail_pmpaddr_write_state s (Z.of_nat index) value in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (index < 16)%nat ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR addr src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite changed rd old) tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros addr old op value changed Hpriv Hindex.
  assert (Hread : exists tp,
    sail_run (with_registers fallback) (ST.Defs.read_reg sail_priv_reg) s
      (ST.register_lookup sail_priv_reg s) s tp /\ Forall scalar_pmp_slot16_event_safe tp).
  { eexists. split; [econstructor; [reflexivity|constructor]|repeat constructor]. }
  destruct Hread as (tp & Hp & Hsafe_p).
  destruct (sail_pmpaddr_indexed_csr_read_exact fallback s index Hindex) as (tr & Hr).
  pose proof (sail_pmpaddr_indexed_csr_read_slot16_safe_trace fallback s index _ _ tr Hindex Hr)
    as Hsafe_r.
  fold addr old in Hr.

  destruct zero.
  - assert (Hacc : Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true =
      ST.CSRRead) by (destruct clear; reflexivity).
    assert (Hcheck : Sail.check_CSR_result addr ST.Machine ST.CSRRead =
      ST.returnM (ST.CSR_Check_OK tt)) by (apply sail_pmpaddr_indexed_csr_machine_check; exact Hindex).
    assert (H344 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false)
      by (unfold addr; do 16 (destruct index as [|index]; [reflexivity|]); lia).
    assert (H144 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false)
      by (unfold addr; do 16 (destruct index as [|index]; [reflexivity|]); lia).
    destruct (ScalarAccessPmpcfgCsrrwSlot16Trace.cfg_safe_xwrite fallback s rd old)
      as (tx & Hx & Hsafe_x).
    rewrite Hacc.
    exists (tp ++ tp ++ tr ++ tx ++ [])%list.
    split; [|repeat (apply Forall_app; split); try assumption; constructor].
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, Hcheck, bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta. rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hx | constructor].
  - assert (Hacc : Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) false =
      ST.CSRReadWrite) by (destruct clear; reflexivity).
    assert (Hcheck : Sail.check_CSR_result addr ST.Machine ST.CSRReadWrite =
      ST.returnM (ST.CSR_Check_OK tt)) by (apply sail_pmpaddr_indexed_csr_machine_check; exact Hindex).
    assert (H344 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false)
      by (unfold addr; do 16 (destruct index as [|index]; [reflexivity|]); lia).
    assert (H144 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false)
      by (unfold addr; do 16 (destruct index as [|index]; [reflexivity|]); lia).
    destruct (sail_pmpaddr_indexed_csr_write_exact fallback s index value Hindex) as (tw & Hw).
    pose proof (sail_pmpaddr_indexed_csr_write_slot16_safe_trace fallback s index value _ _ tw Hindex Hw)
      as Hsafe_w.
    destruct (ScalarAccessPmpcfgCsrrwSlot16Trace.cfg_safe_xwrite fallback changed rd old)
      as (tx & Hx & Hsafe_x).
    rewrite Hacc.
    exists (tp ++ tp ++ tr ++ tw ++ tx ++ [])%list.
    split; [|repeat (apply Forall_app; split); try assumption; constructor].
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, Hcheck, bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta. rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. destruct clear.
    all: eapply sail_run_bind; [exact Hw |].
    all: cbn beta iota zeta; eapply sail_run_bind; [exact Hx | constructor].
Qed.

Theorem scalar_sail_pmpaddr_modify_slot16_safe_trace board mem s index operand rd immediate clear result final trace :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (index < 16)%nat ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.execute (sail_csr_decoded (scalar_pmpaddr_indexed_csr index) operand rd immediate (scalar_cause_modify_op clear)))
    (s, mem) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hpriv Hindex Hrun.
  set (addr := scalar_pmpaddr_indexed_csr index) in *.
  set (old := sail_pmpaddr s (Z.of_nat index)).
  set (op := scalar_cause_modify_op clear) in *.
  set (changed := fun zero src => if zero : bool then s
    else scalar_sail_pmpaddr_write_state s (Z.of_nat index) (scalar_cause_modify_value old src clear)).
  assert (Hexists : exists output expected,
    sail_run (with_registers reject_effects)
      (Sail.execute (sail_csr_decoded addr operand rd immediate op))
      s Sail.RETIRE_SUCCESS output expected /\ Forall scalar_pmp_slot16_event_safe expected).
  { destruct immediate.
    - set (src := @Sail.zero_extend' 5 64 operand).
      set (zero := @eq_vec 5 operand (Sail.zeros' 5)).
      destruct (scalar_doCSR_pmpaddr_modify_slot16_safe_run reject_effects s index rd src clear zero Hpriv Hindex)
        as (expected & Hexpected & Hsafe).
      exists (sail_xwrite (changed zero src) rd old), expected.
      split; [|exact Hsafe].
      change (sail_run (with_registers reject_effects)
        (Sail.execute (ST.CSRImm (addr, operand, ST.Regidx rd, op))) s
        Sail.RETIRE_SUCCESS (sail_xwrite (changed zero src) rd old) expected).
      rewrite execute_csr_imm_shape, execute_CSRImm_shape. exact Hexpected.
    - set (src := sail_xread s operand).
      set (zero := Instances.generic_eq (ST.Regidx operand) Sail.zreg).
      destruct (scalar_doCSR_pmpaddr_modify_slot16_safe_run reject_effects s index rd src clear zero Hpriv Hindex)
        as (expected & Hexpected & Hsafe).
      destruct (ScalarAccessPmpcfgCsrrwSlot16Trace.cfg_safe_xread reject_effects s operand) as (prefix & Hprefix & Hprefix_safe).
      exists (sail_xwrite (changed zero src) rd old), (prefix ++ expected).
      split; [|now apply Forall_app].
      change (sail_run (with_registers reject_effects)
        (Sail.execute (ST.CSRReg (addr, ST.Regidx operand, ST.Regidx rd, op))) s
        Sail.RETIRE_SUCCESS (sail_xwrite (changed zero src) rd old)
        (prefix ++ expected)).
      rewrite execute_csr_reg_shape, execute_CSRReg_shape.
      eapply sail_run_bind; [exact Hprefix|exact Hexpected]. }
  destruct Hexists as (output & expected & Hexpected & Hsafe).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexpected) as Hphysical.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hphysical) as (_ & _ & ->).
  exact Hsafe.
Qed.

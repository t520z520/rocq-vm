(** * Slot 16 event safety for typed PMP address CSRRW/I execution *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  XRegBridge PCBridge ClockBridge FenceEquiv MachineRegisterEquiv CsrExecCore MisaPreservation
  CsrEquiv_PlainRw CsrEquiv_DecodeMscratch CsrComposition ScalarAccessLoadState
  ScalarAccessCsrDecodeComplete ScalarAccessCsrDecodeSymbolicComplete
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  ScalarAccessMscratchWriteback ScalarAccessMachineStatusWriteHart
  PmpEquivTor ScalarAccessPmpaddrWriteExact ScalarAccessPmpaddrIndexedCsr CsrEquiv_TrapCsrs
  CsrEquiv_SupervisorVecSatp SailRunDeterminism
  ScalarAccessPmpSlot16Trace ScalarAccessPmpaddrCsrSlot16Trace ScalarAccessPmpcfgCsrrwSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude CsrBodyMcountinhibit.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Theorem scalar_doCSR_pmpaddr_csrrw_slot16_safe_run fallback s index rd src (zero : bool) :
  let old := if Instances.generic_eq (ST.Regidx rd) Sail.zreg
    then Sail.zeros' 64 else sail_pmpaddr s (Z.of_nat index) in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (index < 16)%nat ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_pmpaddr_indexed_csr index) src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite (scalar_sail_pmpaddr_write_state s (Z.of_nat index) src) rd old) tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros old Hpriv Hindex.
  assert (Hread : exists tp,
    sail_run (with_registers fallback) (ST.Defs.read_reg sail_priv_reg) s
      (ST.register_lookup sail_priv_reg s) s tp /\ Forall scalar_pmp_slot16_event_safe tp).
  { eexists. split; [econstructor; [reflexivity|constructor]|repeat constructor]. }
  destruct Hread as (tp & Hp & Hsafe_p).
  destruct (sail_pmpaddr_indexed_csr_read_exact fallback s index Hindex) as (tr & Hr).
  pose proof (sail_pmpaddr_indexed_csr_read_slot16_safe_trace fallback s index _ _ tr Hindex Hr)
    as Hsafe_r.
  destruct (sail_pmpaddr_indexed_csr_write_exact fallback s index src Hindex) as (tw & Hw).
  pose proof (sail_pmpaddr_indexed_csr_write_slot16_safe_trace fallback s index src _ _ tw Hindex Hw)
    as Hsafe_w.
  destruct (ScalarAccessPmpcfgCsrrwSlot16Trace.cfg_safe_xwrite fallback (scalar_sail_pmpaddr_write_state s (Z.of_nat index) src) rd old)
    as (tx & Hx & Hsafe_x).
  assert (Hcheck : forall access,
    Sail.check_CSR_result (scalar_pmpaddr_indexed_csr index) ST.Machine access =
      ST.returnM (ST.CSR_Check_OK tt)) by (intro access; apply sail_pmpaddr_indexed_csr_machine_check; exact Hindex).
  assert (H344 : @eq_vec 12 (scalar_pmpaddr_indexed_csr index)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false)
    by (do 16 (destruct index as [|index]; [reflexivity|]); lia).
  assert (H144 : @eq_vec 12 (scalar_pmpaddr_indexed_csr index)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false)
    by (do 16 (destruct index as [|index]; [reflexivity|]); lia).
  unfold old in Hx. unfold Sail.doCSR.
  destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg).
  - exists (tp ++ tp ++ tw ++ tx ++ [])%list.
    split; [|repeat (apply Forall_app; split); try assumption; constructor].
    eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv.
    cbn [Sail.csr_access_type]. rewrite Hcheck, bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, H344, H144.
    rewrite CsrBodyMcountinhibit.generic_neq_csrwrite_self, CsrBodyMcountinhibit.generic_eq_csrwrite_csrread.
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta. eapply sail_run_bind; [exact Hx | constructor].
  - exists (tp ++ tp ++ tr ++ tw ++ tx ++ [])%list.
    split; [|repeat (apply Forall_app; split); try assumption; constructor].
    eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv.
    cbn [Sail.csr_access_type]. rewrite Hcheck, bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta. rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta. eapply sail_run_bind; [exact Hx | constructor].
Qed.

Theorem scalar_sail_pmpaddr_csrrw_slot16_safe_trace board mem s index operand rd immediate result final trace :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (index < 16)%nat ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.execute (sail_csr_decoded (scalar_pmpaddr_indexed_csr index) operand rd immediate ST.CSRRW))
    (s, mem) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hpriv Hindex Hrun.
  set (addr := scalar_pmpaddr_indexed_csr index) in *.
  set (old := if Instances.generic_eq (ST.Regidx rd) Sail.zreg
    then Sail.zeros' 64 else sail_pmpaddr s (Z.of_nat index)).
  assert (Hexists : exists output expected,
    sail_run (with_registers reject_effects)
      (Sail.execute (sail_csr_decoded addr operand rd immediate ST.CSRRW))
      s Sail.RETIRE_SUCCESS output expected /\ Forall scalar_pmp_slot16_event_safe expected).
  { destruct immediate.
    - set (src := @Sail.zero_extend' 5 64 operand).
      set (zero := @eq_vec 5 operand (Sail.zeros' 5)).
      destruct (scalar_doCSR_pmpaddr_csrrw_slot16_safe_run reject_effects s index rd src zero Hpriv Hindex)
        as (expected & Hexpected & Hsafe).
      exists (sail_xwrite (scalar_sail_pmpaddr_write_state s (Z.of_nat index) src) rd old), expected.
      split; [|exact Hsafe].
      change (sail_run (with_registers reject_effects)
        (Sail.execute (ST.CSRImm (addr, operand, ST.Regidx rd, ST.CSRRW))) s
        Sail.RETIRE_SUCCESS (sail_xwrite (scalar_sail_pmpaddr_write_state s (Z.of_nat index) src) rd old) expected).
      rewrite execute_csr_imm_shape, execute_CSRImm_shape. exact Hexpected.
    - set (src := sail_xread s operand).
      set (zero := Instances.generic_eq (ST.Regidx operand) Sail.zreg).
      destruct (scalar_doCSR_pmpaddr_csrrw_slot16_safe_run reject_effects s index rd src zero Hpriv Hindex)
        as (expected & Hexpected & Hsafe).
      destruct (ScalarAccessPmpcfgCsrrwSlot16Trace.cfg_safe_xread reject_effects s operand) as (prefix & Hprefix & Hprefix_safe).
      exists (sail_xwrite (scalar_sail_pmpaddr_write_state s (Z.of_nat index) src) rd old), (prefix ++ expected).
      split; [|now apply Forall_app].
      change (sail_run (with_registers reject_effects)
        (Sail.execute (ST.CSRReg (addr, ST.Regidx operand, ST.Regidx rd, ST.CSRRW))) s
        Sail.RETIRE_SUCCESS (sail_xwrite (scalar_sail_pmpaddr_write_state s (Z.of_nat index) src) rd old)
        (prefix ++ expected)).
      rewrite execute_csr_reg_shape, execute_CSRReg_shape.
      eapply sail_run_bind; [exact Hprefix|exact Hexpected]. }
  destruct Hexists as (output & expected & Hexpected & Hsafe).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexpected) as Hphysical.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hphysical) as (_ & _ & ->).
  exact Hsafe.
Qed.

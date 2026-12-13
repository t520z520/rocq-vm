(** * Slot 16 event safety for typed packed PMP configuration CSRRW/I execution *)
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
  ScalarAccessPmpcfgRegisterWrite ScalarAccessPmpcfgCsrWrite ScalarAccessPmpcfgCsrRelation
  ScalarAccessPmpcfgPackRelation CsrEquiv_TrapCsrs
  CsrEquiv_SupervisorVecSatp SailRunDeterminism
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpcfgSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude CsrBodyMcountinhibit.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.




Local Lemma cfg_safe_xread fallback s r :
  exists tr, sail_run (with_registers fallback) (Sail.rX_bits (ST.Regidx r))
    s (sail_xread s r) s tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  rewrite sail_rX_bits_shape. unfold sail_xread.
  destruct (sail_xreg r); eexists; split.
  - econstructor; [reflexivity|constructor].
  - repeat constructor.
  - replace (Z_to_bv 64 0) with Sail.zero_reg by (apply bv_eq; reflexivity).
    constructor.
  - constructor.
Qed.

Local Lemma cfg_safe_xwrite fallback s r v :
  exists tr, sail_run (with_registers fallback) (Sail.wX_bits (ST.Regidx r) v)
    s tt (sail_xwrite s r v) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  rewrite sail_wX_bits_shape. unfold sail_xwrite.
  destruct (sail_xreg r); eexists; split.
  - econstructor; [reflexivity|constructor].
  - repeat constructor.
  - constructor.
  - constructor.
Qed.

Theorem scalar_doCSR_pmpcfg_csrrw_slot16_safe_run fallback s second rd src (zero : bool) :
  let old := if Instances.generic_eq (ST.Regidx rd) Sail.zreg
    then Sail.zeros' 64 else scalar_sail_pmpcfg_packed second s in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  scalar_pmp_slot16_not_tor_locked s ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_pmpcfg_csr_addr second) src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite (scalar_pmpcfg_register_write_state second s src) rd old) tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros old Hpriv Hslot.
  assert (Hread : exists tp,
    sail_run (with_registers fallback) (ST.Defs.read_reg sail_priv_reg) s
      (ST.register_lookup sail_priv_reg s) s tp /\ Forall scalar_pmp_slot16_event_safe tp).
  { eexists. split; [econstructor; [reflexivity|constructor]|repeat constructor]. }
  destruct Hread as (tp & Hp & Hsafe_p).
  destruct (ScalarAccessPmpcfgSlot16Trace.cfg_read_safe fallback second s)
    as (tr & Hr & Hsafe_r).
  assert (Hread_csr : Sail.read_CSR (scalar_pmpcfg_csr_addr second) =
    Sail.pmpReadCfgReg (if second then 2 else 0)) by (destruct second; reflexivity).
  rewrite <- Hread_csr in Hr.
  destruct (sail_pmpcfg_csr_write_exact fallback second s src) as (tw & Hw).
  pose proof (sail_pmpcfg_csr_write_slot16_safe_trace fallback second s src _ _ tw Hw Hslot) as Hsafe_w.
  destruct (cfg_safe_xwrite fallback (scalar_pmpcfg_register_write_state second s src) rd old)
    as (tx & Hx & Hsafe_x).
  assert (Hcheck : forall access,
    Sail.check_CSR_result (scalar_pmpcfg_csr_addr second) ST.Machine access =
      ST.returnM (ST.CSR_Check_OK tt)) by (destruct second, access; vm_compute; reflexivity).
  assert (H344 : @eq_vec 12 (scalar_pmpcfg_csr_addr second)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false)
    by (destruct second; reflexivity).
  assert (H144 : @eq_vec 12 (scalar_pmpcfg_csr_addr second)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false)
    by (destruct second; reflexivity).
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

Theorem scalar_sail_pmpcfg_csrrw_slot16_safe_trace board mem s second operand rd immediate result final trace :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  scalar_pmp_slot16_not_tor_locked s ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.execute (sail_csr_decoded (scalar_pmpcfg_csr_addr second) operand rd immediate ST.CSRRW))
    (s, mem) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hpriv Hslot Hrun.
  set (addr := scalar_pmpcfg_csr_addr second) in *.
  set (old := if Instances.generic_eq (ST.Regidx rd) Sail.zreg
    then Sail.zeros' 64 else scalar_sail_pmpcfg_packed second s).
  assert (Hexists : exists output expected,
    sail_run (with_registers reject_effects)
      (Sail.execute (sail_csr_decoded addr operand rd immediate ST.CSRRW))
      s Sail.RETIRE_SUCCESS output expected /\ Forall scalar_pmp_slot16_event_safe expected).
  { destruct immediate.
    - set (src := @Sail.zero_extend' 5 64 operand).
      set (zero := @eq_vec 5 operand (Sail.zeros' 5)).
      destruct (scalar_doCSR_pmpcfg_csrrw_slot16_safe_run reject_effects s second rd src zero Hpriv Hslot)
        as (expected & Hexpected & Hsafe).
      exists (sail_xwrite (scalar_pmpcfg_register_write_state second s src) rd old), expected.
      split; [|exact Hsafe].
      change (sail_run (with_registers reject_effects)
        (Sail.execute (ST.CSRImm (addr, operand, ST.Regidx rd, ST.CSRRW))) s
        Sail.RETIRE_SUCCESS (sail_xwrite (scalar_pmpcfg_register_write_state second s src) rd old) expected).
      rewrite execute_csr_imm_shape, execute_CSRImm_shape. exact Hexpected.
    - set (src := sail_xread s operand).
      set (zero := Instances.generic_eq (ST.Regidx operand) Sail.zreg).
      destruct (scalar_doCSR_pmpcfg_csrrw_slot16_safe_run reject_effects s second rd src zero Hpriv Hslot)
        as (expected & Hexpected & Hsafe).
      destruct (cfg_safe_xread reject_effects s operand) as (prefix & Hprefix & Hprefix_safe).
      exists (sail_xwrite (scalar_pmpcfg_register_write_state second s src) rd old), (prefix ++ expected).
      split; [|now apply Forall_app].
      change (sail_run (with_registers reject_effects)
        (Sail.execute (ST.CSRReg (addr, ST.Regidx operand, ST.Regidx rd, ST.CSRRW))) s
        Sail.RETIRE_SUCCESS (sail_xwrite (scalar_pmpcfg_register_write_state second s src) rd old)
        (prefix ++ expected)).
      rewrite execute_csr_reg_shape, execute_CSRReg_shape.
      eapply sail_run_bind; [exact Hprefix|exact Hexpected]. }
  destruct Hexists as (output & expected & Hexpected & Hsafe).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexpected) as Hphysical.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hphysical) as (_ & _ & ->).
  exact Hsafe.
Qed.

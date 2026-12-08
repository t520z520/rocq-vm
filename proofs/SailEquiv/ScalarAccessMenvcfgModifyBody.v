(** * Generated execute for all machine menvcfg set and clear forms *)
From Stdlib Require Import ZArith Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge PCBridge
  ClockBridge PrivEquiv_MretSret MachineRegisterEquiv CsrEquiv_TrapCsrs CsrEquiv_SupervisorVecSatp ScalarAccessLoadState CsrExecCore CsrEquiv_DecodeMscratch ScalarAccessCauseModify
  ScalarAccessMscratchWriteback SailScalarPhysicalBus ScalarAccessPmaRangeComposition.
From RocqVMProofs.SailEquiv Require Import ScalarAccessMenvcfgWriteMask ScalarAccessMachineMenvcfgWriteBody.
From RocqVMProofs.SailEquiv Require Import ScalarAccessMenvcfgModify ScalarAccessMenvcfgWriteBoundary.

From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Theorem scalar_sail_menvcfg_modify_body board mem h s (operand rd : reg_id) immediate clear mtime cs' :
  let addr := scalar_menvcfg_addr in
  let op := scalar_cause_modify_op clear in
  let writeback := scalar_csrrw_menvcfg_old h rd in
  let after := scalar_menvcfg_modify_after h operand mtime cs' in
  let zero := bool_decide (bv_unsigned operand = 0) in
  let changed := if zero then s else ST.register_set scalar_menvcfg_reg (csr_menvcfg cs') s in
  let body := sail_xwrite changed rd writeback in
  let instruction := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate op in
  R_hart h s -> hart_priv h = PrivM ->
  scalar_menvcfg_fiom_stce_only (csr_menvcfg (hart_csr h)) ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled ST.Ext_U) s true s tr) ->
  scalar_menvcfg_modify_csr h operand immediate clear = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h after) rd writeback) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros addr op writeback after zero changed body instruction Hrel Hmachine Hguard HS Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  pose proof (R_hart_menvcfg h s Hrel) as Hold.
  change (ST.register_lookup scalar_menvcfg_reg s = csr_menvcfg (hart_csr h)) in Hold.
  set (old := csr_menvcfg (hart_csr h)).
  set (src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  assert (Hsrc : src = scalar_menvcfg_operand h immediate operand).
  { destruct immediate; [reflexivity | symmetry; exact (R_hart_xregs _ _ Hrel operand)]. }
  assert (Hwb : forall st, sail_xwrite st rd old = sail_xwrite st rd writeback).
  { intro st. unfold writeback, scalar_csrrw_menvcfg_old.
    destruct (bool_decide (bv_unsigned rd = 0)) eqn:Hzero; [|reflexivity].
    apply bool_decide_eq_true in Hzero. apply sail_xreg_none in Hzero.
    unfold sail_xwrite. now rewrite Hzero. }
  pose proof (scalar_menvcfg_modify_selected _ _ _ _ _ Hwrite) as Hselected.
  change (csr_menvcfg cs' = if zero then old else
    bv_and (scalar_cause_modify_value old (scalar_menvcfg_operand h immediate operand) clear) menvcfg_writable_mask) in Hselected.
  assert (Hguard' : scalar_menvcfg_fiom_stce_only (ST.register_lookup scalar_menvcfg_reg s)) by now rewrite Hold.
  destruct (scalar_doCSR_menvcfg_modify_runs reject_effects s rd src clear zero Hpriv Hguard' HS)
    as (tdo & Hdo).
  set (generated_old := ST.register_lookup scalar_menvcfg_reg s).
  assert (Hbody : (if zero then sail_xwrite s rd generated_old
    else sail_xwrite (ST.register_set scalar_menvcfg_reg
      (bv_and (scalar_cause_modify_value generated_old src clear) menvcfg_writable_mask) s) rd generated_old) = body).
  { unfold body, changed, generated_old. rewrite Hsrc, Hselected, Hold.
    destruct zero; apply Hwb. }
  change (sail_run (with_registers reject_effects)
    (Sail.doCSR addr src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS (if zero then sail_xwrite s rd generated_old else
      sail_xwrite (ST.register_set scalar_menvcfg_reg (bv_and (scalar_cause_modify_value generated_old src clear) menvcfg_writable_mask) s)
        rd generated_old) tdo) in Hdo.
  rewrite Hbody in Hdo.
  assert (Hrun : exists tr, sail_run (with_registers reject_effects) (Sail.execute instruction)
    s Sail.RETIRE_SUCCESS body tr).
  { destruct immediate.
    - assert (Htest : @eq_vec 5 operand (Sail.zeros' 5) = zero).
      { unfold zero. apply Bool.eq_true_iff_eq. rewrite eq_vec_true_iff, bool_decide_eq_true.
        split; [intros ->; reflexivity | intro Hzero; apply bv_eq; exact Hzero]. }
      apply (execute_csr_imm_from_doCSR reject_effects s addr operand rd op body tdo).
      rewrite Htest. exact Hdo.
    - assert (Htest : Instances.generic_eq (ST.Regidx operand) Sail.zreg = zero)
        by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero operand).
      apply (execute_csr_reg_from_doCSR reject_effects s addr operand rd op body tdo).
      change (sail_run (with_registers reject_effects)
        (Sail.doCSR addr (sail_xread s operand) (ST.Regidx rd) op
          (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg)
            (Instances.generic_eq (ST.Regidx operand) Sail.zreg)))
        s Sail.RETIRE_SUCCESS body tdo).
      rewrite Htest. exact Hdo. }
  destruct Hrun as [tr Hrun].
  split.
  - exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - unfold body, changed. split.
    + apply R_hart_write_xreg.
      unfold after, scalar_menvcfg_modify_after.
      fold zero.
      unfold scalar_menvcfg_modify_csr in Hwrite. fold zero in Hwrite.
      destruct zero.
      * inversion Hwrite; subst cs'. replace (set_csr h (hart_csr h)) with h by (destruct h; reflexivity).
        exact Hrel.
      * apply scalar_menvcfg_latch_preserves_hart_relation.
        exact (ScalarAccessMachineMenvcfgWriteBody.scalar_menvcfg_set_hart_frame _ _ _ _ Hrel Hwrite).
    + rewrite xwrite_preserves_sail_nextpc. destruct zero; [reflexivity|].
      unfold sail_nextpc.
      rewrite register_lookup_set_other by reflexivity. reflexivity.
Qed.

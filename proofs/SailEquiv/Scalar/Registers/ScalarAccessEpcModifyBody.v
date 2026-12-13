(** * Generated execute for all machine mepc/sepc set and clear forms *)
From Stdlib Require Import ZArith Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge PCBridge
  ClockBridge PrivEquiv_MretSret MachineRegisterEquiv ScalarAccessLoadState CsrExecCore CsrEquiv_DecodeMscratch ScalarAccessCauseModify
  ScalarAccessMscratchWriteback SailScalarPhysicalBus ScalarAccessPmaRangeComposition.
From RocqVMProofs.SailEquiv Require Import ScalarAccessEpcWrite.
From RocqVMProofs.SailEquiv Require Import ScalarAccessEpcModify.

From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Theorem scalar_sail_epc_modify_body board mem h s supervisor (operand rd : reg_id) immediate clear cs' :
  let addr := scalar_epc_addr supervisor in
  let op := scalar_cause_modify_op clear in
  let writeback := scalar_csrrw_epc_old h supervisor rd in
  let zero := bool_decide (bv_unsigned operand = 0) in
  let changed := if zero then s else scalar_epc_set s supervisor (scalar_epc_get cs' supervisor) in
  let body := sail_xwrite changed rd writeback in
  let instruction := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate op in
  R_hart h s -> hart_priv h = PrivM ->
  epc_aligned (csr_misa (hart_csr h)) (scalar_epc_get (hart_csr h) supervisor) ->
  (supervisor = true -> exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  scalar_epc_modify_csr h supervisor operand immediate clear = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd writeback) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros addr op writeback zero changed body instruction Hrel Hmachine Halign HS Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  pose proof (ScalarAccessEpcWrite.scalar_epc_hart_lookup h s supervisor Hrel) as Hold.
  unfold R_scalar_epc in Hold.
  assert (Halign_sail : epc_aligned (ST.register_lookup SailPostlude.sail_misa_reg s)
    (scalar_epc_lookup s supervisor)).
  { rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hrel)), Hold. exact Halign. }
  set (old := scalar_epc_get (hart_csr h) supervisor).
  set (src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  assert (Hsrc : src = scalar_epc_operand h immediate operand).
  { destruct immediate; [reflexivity | symmetry; exact (R_hart_xregs _ _ Hrel operand)]. }
  assert (Hwb : forall st, sail_xwrite st rd old = sail_xwrite st rd writeback).
  { intro st. unfold writeback, scalar_csrrw_epc_old.
    destruct (bool_decide (bv_unsigned rd = 0)) eqn:Hzero; [|reflexivity].
    apply bool_decide_eq_true in Hzero. apply sail_xreg_none in Hzero.
    unfold sail_xwrite. now rewrite Hzero. }
  pose proof (scalar_epc_modify_selected _ _ _ _ _ _ Hwrite) as Hselected.
  change (scalar_epc_get cs' supervisor = if zero then old else
    legalize_epc (scalar_cause_modify_value old (scalar_epc_operand h immediate operand) clear)) in Hselected.
  destruct (scalar_doCSR_epc_modify_runs reject_effects s supervisor rd src clear zero Hpriv Halign_sail HS)
    as (tdo & Hdo).
  set (generated_old := scalar_epc_lookup s supervisor).
  assert (Hbody : (if zero then sail_xwrite s rd generated_old
    else sail_xwrite (scalar_epc_set s supervisor
      (legalize_epc (scalar_cause_modify_value generated_old src clear))) rd generated_old) = body).
  { unfold body, changed, generated_old. rewrite Hsrc, Hselected, Hold.
    destruct zero; apply Hwb. }
  change (sail_run (with_registers reject_effects)
    (Sail.doCSR addr src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS (if zero then sail_xwrite s rd generated_old else
      sail_xwrite (scalar_epc_set s supervisor (legalize_epc (scalar_cause_modify_value generated_old src clear)))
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
      unfold scalar_epc_modify_csr in Hwrite. fold zero in Hwrite.
      destruct zero.
      * inversion Hwrite; subst cs'. replace (set_csr h (hart_csr h)) with h by (destruct h; reflexivity).
        exact Hrel.
      * exact (ScalarAccessEpcWrite.scalar_epc_set_hart_frame _ _ _ _ _ Hrel Hwrite).
    + rewrite xwrite_preserves_sail_nextpc. destruct zero; [reflexivity|].
      unfold sail_nextpc, scalar_epc_set.
      rewrite register_lookup_set_other by (destruct supervisor; reflexivity). reflexivity.
Qed.

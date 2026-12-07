(** * Nonzero-source set and clear operations on mcause and scause *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge PCBridge
  ClockBridge FenceEquiv CsrExecCore CsrEquiv_TrapCsrs ScalarAccessCauseWrite ScalarAccessBoardCauseWrite
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition ScalarAccessLoadState.

Open Scope Z_scope.

Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_cause_modify_op (clear : bool) : ST.csrop :=
  if clear then ST.CSRRC else ST.CSRRS.

Definition scalar_cause_modify_value (old src : word64) (clear : bool) : word64 :=
  if clear then bv_and old (bv_not src) else bv_or old src.

Lemma scalar_cause_modify_warl cs cs' supervisor src clear :
  let old := scalar_cause_get cs supervisor in
  let update := scalar_cause_modify_value old src clear in
  csr_write cs PrivM (scalar_cause_addr supervisor) update = Some cs' ->
  scalar_cause_get cs' supervisor = legalize_cause_rva20s64 old update supervisor.
Proof. exact (scalar_source_cause_write_value cs cs' supervisor _). Qed.

Theorem scalar_doCSR_cause_modify_nonzero_runs fallback s supervisor rd src clear :
  let op := scalar_cause_modify_op clear in
  let old := scalar_cause_lookup s supervisor in
  let w := legalize_cause_rva20s64 old (scalar_cause_modify_value old src clear) supervisor in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (supervisor = true -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_cause_addr supervisor) src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) false))
    s Sail.RETIRE_SUCCESS (sail_xwrite (scalar_cause_set s supervisor w) rd old) tr.
Proof.
  intros op old w Hpriv HS.
  assert (Hw : forall v, exists f tr,
    sail_run (with_registers fallback) (Sail.write_CSR (scalar_cause_addr supervisor) v) s
      (@Values.Ok word64 unit f)
      (scalar_cause_set s supervisor (legalize_cause_rva20s64 old v supervisor)) tr).
  { intro v. destruct (scalar_sail_cause_write_runs fallback s supervisor v Hpriv) as [tr Htr].
    eexists. exists tr. exact Htr. }
  pose proof (doCSR_trap_csrrs_machine (scalar_cause_addr supervisor) (scalar_cause_reg supervisor)
    (fun prev v => legalize_cause_rva20s64 prev v supervisor) fallback s rd src false old Hpriv
    (ScalarAccessCauseWrite.scalar_cause_addr_not_mip supervisor)
    (ScalarAccessCauseWrite.scalar_cause_addr_not_sip supervisor)
    (fun a => ScalarAccessCauseWrite.scalar_cause_csr_check_runs fallback s supervisor a HS)
    (ScalarAccessCauseWrite.scalar_cause_csr_read_runs fallback s supervisor Hpriv) Hw) as Hset.
  pose proof (doCSR_trap_csrrc_machine (scalar_cause_addr supervisor) (scalar_cause_reg supervisor)
    (fun prev v => legalize_cause_rva20s64 prev v supervisor) fallback s rd src false old Hpriv
    (ScalarAccessCauseWrite.scalar_cause_addr_not_mip supervisor)
    (ScalarAccessCauseWrite.scalar_cause_addr_not_sip supervisor)
    (fun a => ScalarAccessCauseWrite.scalar_cause_csr_check_runs fallback s supervisor a HS)
    (ScalarAccessCauseWrite.scalar_cause_csr_read_runs fallback s supervisor Hpriv) Hw) as Hclear.
  destruct clear; [exact Hclear | exact Hset].
Qed.

Definition scalar_cause_modify_operand h immediate operand :=
  if immediate : bool then zext64 operand else read_xreg h operand.

Theorem scalar_cause_modify_nonzero_body board mem h s supervisor (operand rd : reg_id) (immediate clear : bool) cs' :
  let op := scalar_cause_modify_op clear in
  let addr := scalar_cause_addr supervisor in
  let old := scalar_cause_get (hart_csr h) supervisor in
  let new := scalar_cause_get cs' supervisor in
  let changed := scalar_cause_set s supervisor new in
  let body := sail_xwrite changed rd old in
  let instruction := if immediate then ST.CSRImm (addr, operand, ST.Regidx rd, op)
    else ST.CSRReg (addr, ST.Regidx operand, ST.Regidx rd, op) in
  let update := scalar_cause_modify_value old (scalar_cause_modify_operand h immediate operand) clear in
  bv_unsigned operand <> 0 ->
  R_hart h s -> hart_priv h = PrivM ->
  (supervisor = true -> exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  csr_write (hart_csr h) PrivM addr update = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd old) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros op addr old new changed body instruction update Hnonzero Hrel Hmachine HS Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  pose proof (ScalarAccessBoardCauseWrite.scalar_cause_hart_lookup h s supervisor Hrel) as Hold.
  unfold R_scalar_cause in Hold.
  set (src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  assert (Hsrc : src = scalar_cause_modify_operand h immediate operand).
  { destruct immediate; [reflexivity | symmetry; exact (R_hart_xregs _ _ Hrel operand)]. }
  destruct (scalar_doCSR_cause_modify_nonzero_runs reject_effects s supervisor rd src clear Hpriv HS)
    as (tdo & Hdo).
  assert (Hupdate : legalize_cause_rva20s64 (scalar_cause_lookup s supervisor)
    (scalar_cause_modify_value (scalar_cause_lookup s supervisor) src clear) supervisor = new).
  { rewrite Hsrc, Hold. symmetry. exact (scalar_cause_modify_warl _ _ _ _ _ Hwrite). }
  rewrite Hupdate, Hold in Hdo.
  assert (Hrun : exists tr, sail_run (with_registers reject_effects) (Sail.execute instruction)
    s Sail.RETIRE_SUCCESS body tr).
  { destruct immediate.
    - assert (Htest : @eq_vec 5 operand (Sail.zeros' 5) = false).
      { apply eq_vec_false_iff. intro Hzero. apply Hnonzero. now rewrite Hzero. }
      apply (execute_csr_imm_from_doCSR reject_effects s addr operand rd op body tdo).
      now rewrite Htest.
    - assert (Htest : Instances.generic_eq (ST.Regidx operand) Sail.zreg = false).
      { rewrite ScalarAccessBoardCauseWrite.scalar_board_cause_rd_zero. now apply bool_decide_eq_false_2. }
      apply (execute_csr_reg_from_doCSR reject_effects s addr operand rd op body tdo).
      change (sail_run (with_registers reject_effects)
        (Sail.doCSR addr (sail_xread s operand) (ST.Regidx rd) op
          (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg)
            (Instances.generic_eq (ST.Regidx operand) Sail.zreg)))
        s Sail.RETIRE_SUCCESS body tdo).
      now rewrite Htest. }
  destruct Hrun as [tr Hrun].
  split.
  - exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - unfold body, changed. split.
    + apply R_hart_write_xreg. now apply ScalarAccessBoardCauseWrite.scalar_cause_set_hart_frame with (v := update).
    + rewrite xwrite_preserves_sail_nextpc. unfold sail_nextpc, scalar_cause_set.
      rewrite register_lookup_set_other by (destruct supervisor; reflexivity). reflexivity.
Qed.

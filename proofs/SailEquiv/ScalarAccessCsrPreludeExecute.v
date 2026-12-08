(** * Concrete Sail execute endpoints for CSR setup writes to x0 *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Instances Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge
  CsrExecCore CsrComposition CsrEquiv_DecodeMscratch ClockBridge PrivEquiv_MretSret
  SailScalarPhysicalBus ScalarAccessEpcWrite ScalarAccessPmaRangeComposition
  ScalarAccessPmpcfgCsrWrite ScalarAccessPmpcfgRegisterWrite ScalarAccessPmpcfgWriteBody
  ScalarAccessPmpaddrIndexedCsr ScalarAccessPmpaddrWriteExact ScalarAccessPmpaddrIndexedWriteBody.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Theorem sail_execute_mepc_csrrw_x0 board mem s operand :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  epc_aligned (ST.register_lookup SailPostlude.sail_misa_reg s) (scalar_epc_lookup s false) ->
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (sail_csr_decoded (scalar_epc_addr false) operand (Z_to_bv 5 0) false ST.CSRRW))
    (s, mem) Sail.RETIRE_SUCCESS
    (scalar_epc_set s false (legalize_epc (sail_xread s operand)), mem) trace.
Proof.
  intros Hmachine Haligned.
  set (rd := Z_to_bv 5 0).
  set (src := sail_xread s operand).
  set (src_zero := Instances.generic_eq (ST.Regidx operand) Sail.zreg).
  destruct (scalar_doCSR_epc_csrrw_runs reject_effects s false rd src src_zero
    Hmachine Haligned ltac:(discriminate)) as (tdo & Hdo).
  set (body := scalar_epc_set s false (legalize_epc src)).
  change (sail_run (with_registers reject_effects)
    (Sail.doCSR (scalar_epc_addr false) src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) src_zero))
    s Sail.RETIRE_SUCCESS body tdo) in Hdo.
  destruct (execute_csr_reg_from_doCSR reject_effects s (scalar_epc_addr false)
    operand rd ST.CSRRW body tdo Hdo) as (trace & Hrun).
  exists trace.
  exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hrun).
Qed.

Theorem sail_execute_pmpaddr_csrrw_x0 board mem s index operand :
  (index < 16)%nat ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (sail_csr_decoded (scalar_pmpaddr_indexed_csr index) operand
      (Z_to_bv 5 0) false ST.CSRRW)) (s, mem) Sail.RETIRE_SUCCESS
    (scalar_sail_pmpaddr_write_state s (Z.of_nat index) (sail_xread s operand), mem) trace.
Proof.
  intros Hindex Hmachine.
  set (rd := Z_to_bv 5 0).
  set (src := sail_xread s operand).
  set (src_zero := Instances.generic_eq (ST.Regidx operand) Sail.zreg).
  destruct (scalar_doCSR_pmpaddr_indexed_csrrw_runs reject_effects s index rd src src_zero
    Hindex Hmachine) as (tdo & Hdo).
  set (body := scalar_sail_pmpaddr_write_state s (Z.of_nat index) src).
  change (sail_run (with_registers reject_effects)
    (Sail.doCSR (scalar_pmpaddr_indexed_csr index) src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) src_zero))
    s Sail.RETIRE_SUCCESS body tdo) in Hdo.
  destruct (execute_csr_reg_from_doCSR reject_effects s (scalar_pmpaddr_indexed_csr index)
    operand rd ST.CSRRW body tdo Hdo) as (trace & Hrun).
  exists trace.
  exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hrun).
Qed.

Theorem sail_execute_pmpcfg_csrrwi_x0 board mem s second operand :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (sail_csr_decoded (scalar_pmpcfg_csr_addr second) operand
      (Z_to_bv 5 0) true ST.CSRRW)) (s, mem) Sail.RETIRE_SUCCESS
    (scalar_pmpcfg_register_write_state second s (@Sail.zero_extend' 5 64 operand), mem) trace.
Proof.
  intros Hmachine.
  set (rd := Z_to_bv 5 0).
  set (src := @Sail.zero_extend' 5 64 operand).
  set (src_zero := @eq_vec 5 operand (Sail.zeros' 5)).
  destruct (scalar_doCSR_pmpcfg_csrrw_runs reject_effects s second rd src src_zero
    Hmachine) as (tdo & Hdo).
  set (body := scalar_pmpcfg_register_write_state second s src).
  change (sail_run (with_registers reject_effects)
    (Sail.doCSR (scalar_pmpcfg_csr_addr second) src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) src_zero))
    s Sail.RETIRE_SUCCESS body tdo) in Hdo.
  destruct (execute_csr_imm_from_doCSR reject_effects s (scalar_pmpcfg_csr_addr second)
    operand rd ST.CSRRW body tdo Hdo) as (trace & Hrun).
  exists trace.
  exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hrun).
Qed.

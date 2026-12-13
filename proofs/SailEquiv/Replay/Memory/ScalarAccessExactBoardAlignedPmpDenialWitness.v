(** * Derive a User PMP CSR denial from configured registers and an aligned instruction *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  MacroSchedule ClockBridge PCBridge BareFetch SailIrqUpdate IrqEquivTimerProfile TrapEquivEntry
  TrapEquivSupervisor ScalarAccessPrivPmpDenied ScalarAccessExactBoardBareFetchSlot16Trace
  ScalarAccessExactBoardAlignedPhaseWitnesses ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem scalar_exact_board_aligned_user_pmp_denied_phases_from_configured_state
    i s rom ram cs target operand rd immediate op dest :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None ->
  ST.register_lookup sail_priv_reg s = ST.User ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  ST.register_lookup r_mie s = sail_zero64 ->
  Z.rem (bv_unsigned (sail_pc s)) 4 = 0 ->
  ram_word32 ram (sail_pc s) = scalar_priv_pmp_word target operand rd immediate op ->
  scalar_priv_pmp_denied target PrivU ->
  scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs PrivU s ram ->
  let cause := exception_code ExcIllegalInstr in
  let delegated := bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s) (Z.to_N cause) in
  Sail.tvec_addr
    (if delegated then ST.register_lookup sail_stvec_reg s else ST.register_lookup sail_mtvec_reg s)
    (Z_to_bv 64 cause) = Some dest ->
  scalar_exact_board_privilege_denied_pmp_bare_round_phases i s (mkSailPhysicalMemory rom ram).
Proof.
  intros HS Hactive Htrigger Hpriv Help Hmie Hpc Hword Htarget Hdomain cause delegated Hvec.
  destruct (scalar_exact_board_quiescent_aligned_base_phases cs PrivU s rom ram
    (scalar_priv_pmp_word target operand rd immediate op) HS Hpriv Hmie Hpc Hword Hdomain)
    as (s_irq & ti & td & reentrant & tf & Hupdate & Hdispatch & Hreenter & Hfetch).
  set (sampled := sample_retirement_state s_irq).
  exists cs, s_irq, sampled, (mkSailPhysicalMemory rom ram), PrivU, target, operand, rd,
    immediate, op, reentrant, ti, td, [], tf, dest.
  cbn zeta.
  repeat first [assumption | split];
    change (Sail.tvec_addr
      (if delegated then ST.register_lookup sail_stvec_reg s else ST.register_lookup sail_mtvec_reg s)
      (Z_to_bv 64 cause) = Some dest); exact Hvec.
Qed.

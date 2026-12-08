(** * Construct the aligned WFI entry phases from registers and RAM *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus MacroSchedule
  BareFetch PCBridge ClockBridge SailIrqUpdate IrqEquivTimerProfile MachineRegisterEquiv
  WfiEquiv_ActiveBody ScalarAccessExactBoardBareFetchSlot16Trace
  ScalarAccessExactBoardAlignedPhaseWitnesses ScalarAccessExactBoardPmpCsrWithWfiEntryReplay.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem scalar_exact_board_aligned_wfi_phases_from_configured_state i s rom ram cs pm :
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  (pm = PrivM \/ pm = PrivS) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup sail_priv_reg s = sail_privilege_of pm ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  ST.register_lookup r_mie s = sail_zero64 ->
  Z.rem (bv_unsigned (sail_pc s)) 4 = 0 ->
  ram_word32 ram (sail_pc s) = wfi_base_word ->
  scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs pm s ram ->
  scalar_exact_board_wfi_entry_round_phases i s (mkSailPhysicalMemory rom ram).
Proof.
  intros Hexit Htick Hmode HS Hactive Hpriv Help Hmie Hpc Hword Hdomain.
  destruct (scalar_exact_board_quiescent_aligned_base_phases cs pm s rom ram
    wfi_base_word HS Hpriv Hmie Hpc Hword Hdomain)
    as (s_irq & ti & td & reentrant & tf & Hupdate & Hdispatch & Hreenter & Hfetch).
  split; [exact Hexit|]. split; [exact Htick|].
  exists cs, s_irq, (sample_retirement_state s_irq), (mkSailPhysicalMemory rom ram),
    pm, reentrant, ti, td, nil, tf.
  exact (conj Hmode (conj HS (conj Hactive (conj Hpriv (conj Hupdate
    (conj Hdispatch (conj Hreenter (conj Hfetch (conj Hdomain Help))))))))).
Qed.

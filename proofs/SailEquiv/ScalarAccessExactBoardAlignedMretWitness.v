(** * Derive actual aligned MRET phases from configured registers and RAM *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule ClockBridge PCBridge SailIrqUpdate IrqEquivTimerProfile
  MachineRegisterEquiv BareFetch PrivEquiv_MretSret
  ScalarAccessExactBoardBareFetchSlot16Trace ScalarAccessUpdateMipRegisterFrame
  ScalarAccessExactBoardAlignedPhaseWitnesses ScalarAccessExactBoardPmpCsrWithMretReplay.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.
Local Definition board := sail_rva20s64_board_config 0x80000000.

Theorem scalar_exact_board_aligned_mret_phases_from_configured_state i s rom ram cs :
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  bv_extract 11 2 (ST.register_lookup mstatus_reg s) <> Z_to_bv 2 2 ->
  bv_bit (ST.register_lookup mstatus_reg s) 39 = false ->
  bv_bit (ST.register_lookup SailPostlude.sail_misa_reg s) 20 = true ->
  epc_aligned (ST.register_lookup SailPostlude.sail_misa_reg s) (ST.register_lookup mepc_reg s) ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  ST.register_lookup r_mie s = sail_zero64 ->
  Z.rem (bv_unsigned (sail_pc s)) 4 = 0 ->
  ram_word32 ram (sail_pc s) = Z_to_bv 32 0x30200073 ->
  scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs PrivM s ram ->
  scalar_exact_board_mret_round_phases i s (mkSailPhysicalMemory rom ram).
Proof.
  intros Hexit Htick HS Hactive Htrigger Hpriv Hmpp Hmpv Hu Halign Help Hmie Hpc Hword Hdomain.
  set (mem := mkSailPhysicalMemory rom ram).
  destruct (scalar_exact_board_quiescent_aligned_base_phases cs PrivM s rom ram (Z_to_bv 32 0x30200073)
    HS Hpriv Hmie Hpc Hword Hdomain) as (s_irq & ti & td & reentrant & tf & Hupdate & Hdispatch & Hreenter & Hfetch).
  set (sampled := sample_retirement_state s_irq).
  split; [exact Hexit|]. split; [exact Htick|].
  exists cs, s_irq, sampled, mem, reentrant, ti, td, [], tf.
  repeat first [assumption | split].
Qed.

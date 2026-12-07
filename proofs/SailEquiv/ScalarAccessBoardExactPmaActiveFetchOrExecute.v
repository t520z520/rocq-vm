(** * An active exact-board round with no selected interrupt fetches or executes *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values MachineWord Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv ClockBridge
  IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessUpdateMip ScalarAccessSampledActiveInversion
  ScalarAccessBoardFetchReplay ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaObservedTrapFetchMatch
  ScalarAccessActiveFetchInstructionBits.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_reachable_active_no_interrupt_reports_fetch_or_execution `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  exists step,
    sail_macro_observation handle step_no false (ST.HART_ACTIVE tt) s (board_memory sys) waiting trace
      (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting step) /\
    ((exists context, step = ST.Step_Fetch_Failure context) \/
     (exists execution info, step = ST.Step_Execute (execution, info))).
Proof.
  intros (Hreach & Hcoherent & Hboundary) Hwait Hnone Hactual.
  set (mem := board_memory sys).
  set (irq := sail_mip_before_callback s).
  set (sampled := sample_retirement_state irq).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (R_hart_active h s Hhart Hwait) as Hinitial.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @Operators_mwords.eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
      (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa; reflexivity).
  destruct (sail_scalar_update_mip_and_sampled_dispatch_none 0x80000000 sys step_no false
    h s mem Hhart HS (scalar_exact_boundary_devices _ _ _ _ Hboundary)
    (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) Hnone)
    as (t_irq & t_dispatch & Hirq & Hdispatch & Hsampled).
  pose proof (R_hart_active h sampled Hsampled Hwait) as Hactive.
  assert (Hirq_active : ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt).
  { unfold sampled in Hactive. now rewrite sample_retirement_lookup_other in Hactive by reflexivity. }
  destruct (sail_macro_sampled_active_inversion board step_no false (fun _ => true)
    s mem irq waiting final final_mem trace t_irq Hirq Hactive Hactual)
    as (observed & (active_regs, active_mem) & t_active & Hactive_run).
  destruct (ScalarAccessBoardExactPmaObservedTrapFetchMatch.scalar_active_dispatch_prefix_from_observed_body
    board step_no false s mem irq mem active_regs active_mem observed t_irq t_active
    Hirq Hirq_active Hactive_run) as (prefix & Hcanonical_prefix).
  destruct (sail_macro_step_has_outcome_observation handle step_no false (fun _ => true)
    (ST.HART_ACTIVE tt) s mem waiting final final_mem trace Hactual Hinitial)
    as (actual_observation & (Hstart & (actual_step & middle & before & after & Hprefix & Htrace & ->))).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hprefix Hcanonical_prefix) as (Hstep & _).
  subst actual_step.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hlegal Hcoherent Haligned)
    as (fetch_txns & source & result & tlb & fetched & t_fetch & _ & Hmatch).
  pose proof Hmatch as (_ & _ & Hagree & Hfetch & _).
  pose proof (sail_scalar_run_hart_active_fetch_form board step_no sampled mem fetched mem
    result t_dispatch t_fetch (active_regs, active_mem) t_active observed Hdispatch Hfetch Hactive_run)
    as Hfetch_form.
  exists observed. split.
  { split; [exact Hstart|]. exists observed, middle, before, after.
    exact (conj Hprefix (conj Htrace eq_refl)). }
  destruct observed as [interrupt | pending | trigger | external_fault | context | execution | reason];
    cbn beta iota zeta in Hfetch_form; try contradiction.
  - subst result. inversion Hagree.
  - left. now exists context.
  - right. destruct execution as [execution info]. now exists execution, info.
Qed.

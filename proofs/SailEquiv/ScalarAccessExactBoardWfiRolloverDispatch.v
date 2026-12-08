(** * After a wake at clock rollover, Sail enters the active no-interrupt path *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ClockBridge HartStateEquiv IrqEquivUpdateFull MacroSchedule
  SeqMacroOutcome ScheduledOutcomeUniqueness ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessBoardExactPmaBoundary ScalarAccessExactBoardWfiWaitingSchedule
  ScalarAccessExactBoardQuietDispatch ScalarAccessExactBoardWfiTwoTimerRollover
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_wfi_rollover_dispatches_no_interrupt `{FloatOps}
    ram_size sys h s start :
  let board := sail_rva20s64_board_config ram_size in
  let clock := sys_clint sys in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  hart_priv h = PrivS ->
  csr_mie (hart_csr h) = Z_to_bv 64 160 ->
  sstc_enabled (hart_csr h) = true ->
  bv_bit (csr_mstatus (hart_csr h)) mstatus_SIE_bit = true ->
  bv_bit (csr_mideleg (hart_csr h)) 7 = false ->
  bv_bit (csr_mideleg (hart_csr h)) 5 = true ->
  bv_unsigned (clint_mtime clock) = 2 ^ 64 - 1 ->
  0 < bv_unsigned (clint_get_mtimecmp clock 0%nat) ->
  0 < bv_unsigned (csr_stimecmp (hart_csr h)) ->
  exists inputs rounds sysf hf sf ti td,
    let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
    let memf := mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf) in
    let irq_regs := sail_mip_before_callback sf in
    let sampled := sample_retirement_state irq_regs in
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem inputs rounds [HWfiWake] /\
    scalar_exact_board_source_waiting_schedule ram_size sys h inputs [HWfiWake] sysf hf /\
    map input_step_no inputs = [start] /\
    map input_mtime inputs = [clint_mtime clock] /\
    bv_unsigned (clint_mtime (sys_clint sysf)) = 0 /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf /\
    sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt)
      (sf, memf) tt (irq_regs, memf) ti /\
    sail_run (sail_scalar_physical_effects board)
      (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, memf) None (sampled, memf) td /\
    R_hart hf sampled /\
    ST.register_lookup SailPostlude.sail_hart_state_reg sampled = ST.HART_ACTIVE tt /\
    R_scalar_direct_translation_cache (hart_tlb hf) sampled /\
    scalar_exact_board_sv39_controls ram_size sampled.
Proof.
  intros board clock Hboundary Hwait Hslot Hpriv Hmie Hstce Hie Hmachine Hsupervisor
    Hlast Hmachine_positive Hsupervisor_positive.
  destruct (scalar_exact_board_dual_timer_wfi_wake_then_quiet_at_rollover ram_size sys h s start
    Hboundary Hwait Hslot Hpriv Hmie Hstce Hie Hmachine Hsupervisor Hlast
    Hmachine_positive Hsupervisor_positive)
    as (inputs & rounds & sysf & hf & sf & Hrun & Hsource & Hnumbers & Htimes &
      Hzero & Hawake & Hquiet & Hfinal & Hsafe & Hguard).
  destruct (scalar_exact_board_quiet_dispatch ram_size sysf hf sf (start + 1)
    Hfinal Hawake Hquiet) as (ti & td & Hupdate & Hdispatch & Hactive).
  exists inputs, rounds, sysf, hf, sf, ti, td.
  split; [exact Hrun|]. split; [exact Hsource|].
  split; [exact Hnumbers|]. split; [exact Htimes|]. split; [exact Hzero|].
  exact (conj Hsafe (conj Hguard (conj Hupdate (conj Hdispatch Hactive)))).
Qed.

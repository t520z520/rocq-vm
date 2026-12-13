(** * First machine timer wake after a finite exact WFI idle prefix *)
From Stdlib Require Import List ZArith PeanoNat Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs MacroSchedule
  SeqMacroOutcome ScheduledOutcomeUniqueness ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaWfiIdle ScalarAccessBoardExactPmaWfiWake
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardWfiWaitingBoundaryCertificate ScalarAccessExactBoardWfiIdleSuffix
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiTimerWake.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_wfi_first_timer_wake `{FloatOps}
    ram_size count sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  csr_mie (hart_csr h) = Z_to_bv 64 128 ->
  (forall n, (n < count)%nat ->
    clint_get_mtip (Nat.iter n clint_tick (sys_clint sys)) 0%nat = false) ->
  clint_get_mtip (Nat.iter count clint_tick (sys_clint sys)) 0%nat = true ->
  exists inputs rounds sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem
      inputs rounds (repeat HWfiIdle count ++ [HWfiWake]) /\
    scalar_exact_board_source_waiting_schedule ram_size sys h inputs
      (repeat HWfiIdle count ++ [HWfiWake]) sysf hf /\
    map input_step_no inputs = scalar_wfi_idle_step_numbers (S count) step_no /\
    map input_mtime inputs = scalar_wfi_sampled_times (S count) (sys_clint sys) /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sysf /\
    R_scalar_exact_board_boundary ram_size sysf hf sf /\
    hart_wait hf = false /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  revert sys h s step_no.
  induction count as [|count IH]; intros sys h s step_no board mem
    Hboundary Hwait Hslot Hmie Hquiet_before Hwhen.
  - assert (Hpending : pending_interrupts (hart_csr h) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) <> Z_to_bv 64 0).
    { rewrite pending_interrupts_only_machine_timer by exact Hmie.
      change (Z_to_bv 64 (if clint_get_mtip (sys_clint sys) 0%nat
        then 128 else 0) <> Z_to_bv 64 0).
      change (clint_get_mtip (sys_clint sys) 0%nat = true) in Hwhen.
      rewrite Hwhen. intro Hzero.
      apply (f_equal bv_unsigned) in Hzero. change (128 = 0) in Hzero. discriminate Hzero. }
    destruct (scalar_exact_board_wfi_wake_macro ram_size sys h s step_no Hboundary Hwait Hpending)
      as (trace & Hsource & Hrun & Hlabel & Hsteps & Hfinal).
    pose proof (scalar_exact_board_wfi_boundary_slot16 ram_size sys h s step_no
      Hboundary Hwait _ _ _ _ Hrun) as Hsafe.
    pose proof (sail_scalar_trace_preserves_pmp_slot16 board _ _ _ _ _ _
      Hrun Hsafe Hslot) as Hfinal_slot.
    exists [sail_board_macro_input ram_size sys step_no false].
    eexists [(false, _, mem, trace)], _, _, _.
    split; [econstructor; [exact Hrun|exact Hlabel|constructor]|].
    split; [econstructor; [exact Hwait|exact Hsource|reflexivity|exact Hsteps|constructor]|].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Hsteps|].
    split; [exact Hfinal|].
    split; [reflexivity|]. split; [constructor; [exact Hsafe|constructor]|exact Hfinal_slot].
  - assert (Hquiet : pending_interrupts (hart_csr h) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) = Z_to_bv 64 0).
    { rewrite pending_interrupts_only_machine_timer by exact Hmie.
      change (Z_to_bv 64 (if clint_get_mtip (sys_clint sys) 0%nat
        then 128 else 0) = Z_to_bv 64 0).
      pose proof (Hquiet_before O (Nat.lt_0_succ count)) as Hnow.
      change (clint_get_mtip (sys_clint sys) 0%nat = false) in Hnow.
      now rewrite Hnow. }
    destruct (scalar_exact_board_wfi_idle_macro ram_size sys h s step_no Hboundary Hwait Hquiet)
      as (trace & Hsource & Hrun & Hlabel & Hsteps & Hnext).
    set (h1 := tick_waiting_hart h) in *.
    set (sys1 := scalar_source_board_tick (scalar_source_board h1 sys (sys_ram sys))) in *.
    pose proof (scalar_exact_board_wfi_boundary_slot16 ram_size sys h s step_no
      Hboundary Hwait _ _ _ _ Hrun) as Hsafe.
    pose proof (sail_scalar_trace_preserves_pmp_slot16 board _ _ _ _ _ _
      Hrun Hsafe Hslot) as Hnext_slot.
    assert (Hquiet_tail : forall n, (n < count)%nat ->
      clint_get_mtip (Nat.iter n clint_tick (sys_clint sys1)) 0%nat = false).
    { intros n Hn.
      change (clint_get_mtip (Nat.iter n clint_tick (clint_tick (sys_clint sys))) 0%nat = false).
      rewrite <- Nat.iter_succ_r. apply Hquiet_before. exact (proj1 (Nat.succ_lt_mono n count) Hn). }
    assert (Hwhen_tail : clint_get_mtip (Nat.iter count clint_tick (sys_clint sys1)) 0%nat = true).
    { change (clint_get_mtip (Nat.iter count clint_tick (clint_tick (sys_clint sys))) 0%nat = true).
      now rewrite <- Nat.iter_succ_r. }
    destruct (IH sys1 h1 _ (step_no + 1) Hnext Hwait Hnext_slot Hmie Hquiet_tail Hwhen_tail)
      as (inputs & rounds & sysf & hf & sf & Hsuffix & Hmatched & Hnumbers & Htimes & Hschedule
        & Hfinal & Hawake & Hsafe_tail & Hfinal_slot).
    exists (sail_board_macro_input ram_size sys step_no false :: inputs).
    eexists ((true, _, mem, trace) :: rounds), sysf, hf, sf.
    split; [econstructor; [exact Hrun|exact Hlabel|exact Hsuffix]|].
    split; [econstructor; [exact Hwait|exact Hsource|reflexivity|exact Hsteps|exact Hmatched]|].
    split.
    { change (step_no :: map input_step_no inputs =
        step_no :: scalar_wfi_idle_step_numbers (S count) (step_no + 1)).
      now rewrite Hnumbers. }
    split.
    { change (clint_mtime (sys_clint sys) :: map input_mtime inputs =
        clint_mtime (sys_clint sys) :: scalar_wfi_sampled_times (S count) (clint_tick (sys_clint sys))).
      now rewrite Htimes. }
    split; [eapply rt_trans; eassumption|].
    split; [exact Hfinal|]. split; [exact Hawake|].
    split; [constructor; assumption|exact Hfinal_slot].
Qed.

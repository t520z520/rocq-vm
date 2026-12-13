(** * Construct an exact-board WFI wake round from an enabled pending interrupt *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule ClockBridge IrqEquivTimerProfile SailIrqUpdate IrqEquivUpdateFull
  WfiEquivWake ScalarAccessPmaRangeComposition ScalarAccessReadMipSlot16Trace
  ScalarAccessUpdateMipSlot16Trace ScalarAccessUpdateMipRegisterFrame
  ScalarAccessExactBoardWfiWakeLabelledPhase.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem sail_scalar_wfi_wake_decision_run board s mem wake :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  neq_vec (and_vec (sail_mip_with_signals sampled) (ST.register_lookup r_mie s))
    sail_zero64 = wake ->
  exists ti tw,
    sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt)
      (s, mem) tt (s_irq, mem) ti /\
    sail_run (sail_scalar_physical_effects board) (Sail.shouldWakeForInterrupt tt)
      (sampled, mem) wake (sampled, mem) tw.
Proof.
  intros HS s_irq sampled Hpending.
  destruct (sail_update_mip_slot16_safe_run reject_effects s HS) as (ti & Hupdate & _).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hupdate) as Hphysical_update.
  pose proof (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti
    HS Hphysical_update) as HS_sampled.
  assert (Hmie : ST.register_lookup sail_mie_reg_wake sampled = ST.register_lookup r_mie s).
  { change (ST.register_lookup r_mie (sample_retirement_state s_irq) = ST.register_lookup r_mie s).
    exact (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      r_mie HS eq_refl eq_refl Hphysical_update). }
  destruct (sail_read_mip_with_signals_slot16_safe_run reject_effects sampled HS_sampled)
    as (tm & Hmip & _).
  destruct (sail_shouldWakeForInterrupt_exact reject_effects sampled
    (sail_mip_with_signals sampled) (ST.register_lookup r_mie s) wake
    (ex_intro _ tm Hmip) Hmie Hpending) as (tw & Hwake).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hwake) as Hphysical_wake.
  exists ti, tw.
  exact (conj Hphysical_update Hphysical_wake).
Qed.

Theorem scalar_exact_board_wfi_wake_phases_from_pending i s mem info :
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_WAITING (ST.WAIT_WFI, info) ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None ->
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  neq_vec (and_vec (sail_mip_with_signals sampled) (ST.register_lookup r_mie s))
    sail_zero64 = true ->
  scalar_exact_board_wfi_wake_round_phases i s mem.
Proof.
  intros Hexit Htick HS Hwaiting Htrigger sampled Hpending.
  destruct (sail_scalar_wfi_wake_decision_run (sail_rva20s64_board_config 0x80000000)
    s mem true HS Hpending) as (ti & tw & Hupdate & Hwake).
  split; [exact Hexit|]. split; [exact Htick|].
  exists info, (sail_mip_before_callback s), ti, tw.
  exact (conj HS (conj Hwaiting (conj Htrigger (conj Hupdate Hwake)))).
Qed.

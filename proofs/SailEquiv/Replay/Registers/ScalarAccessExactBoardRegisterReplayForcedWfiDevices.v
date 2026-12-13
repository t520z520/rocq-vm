(** * Append an actual forced Supervisor WFI trap to a sampled board prefix *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs MacroSchedule SeqMacroOutcome
  HartStateEquiv SeqMacro ScheduledOutcomeUniqueness MacroScheduleTwoWayReplay DirectRelaxedMacro
  ScalarAccessBoardExactPmaClockedSourceSchedule ScalarAccessBoardExactPmaScheduleComposition
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRegisterReplayBoard
  ScalarAccessExactBoardRelaxedTraceReplay ScalarAccessExactBoardWfiForcedTrapMacroAgreementDevices
  ScalarAccessExactBoardRegisterReplayForcedWfi
  ScalarAccessBoardControls ScalarAccessSourceBoardMacro FenceEquiv.

Import ListNotations.
Open Scope Z_scope.

Section RegisterForcedWfi.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Local Definition cause := exception_code ExcIllegalInstr.
Local Definition tval := Z_to_bv 64 0x10500073.

Theorem scalar_exact_board_register_prefix_followed_by_forced_wfi_trap_with_devices
    s mem inputs rounds sp mp i waiting sf mf trace sys h :
  sail_macro_schedule handle
    (scalar_exact_board_register_board_replay_case initial_ram disk sectors)
    s mem inputs rounds sp mp ->
  boundary (sys, h) s mem ->
  (forall sysp hp, boundary (sysp, hp) sp mp -> scalar_exact_board_supervisor_wfi_trap_ready sysp hp) ->
  input_exit_wait i = true ->
  input_tick i = (fun _ => true) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    sp mp waiting sf mf trace ->
  exists canonical sysp hp observations after,
    let label := HTrap false cause tval in
    let labels := map (fun round => macro_boundary_outcome (fst round)) observations in
    Forall2 scalar_board_run_inputs_agree canonical inputs /\
    scalar_exact_board_relaxed_trace_schedule sys h observations sysp hp /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys, h)
      canonical labels (sysp, hp) /\
    boundary (sysp, hp) sp mp /\
    sail_schedule_outcomes handle s mem (inputs ++ [i])
      (rounds ++ [(waiting, sf, mf, trace)]) (labels ++ [label]) /\
    waiting = false /\ mf = mp /\ R_hart after sf /\
    scalar_board_controls_preserved sp sf /\
    ST.register_lookup sail_tlb_reg sf = ST.register_lookup sail_tlb_reg sp /\
    R_sail_board_devices (scalar_source_board_tick sysp) sf /\
    paired_steps (board_to_platform_cfg board 0)
      (input_hart_irqs (sail_board_macro_input 0x80000000 sysp (input_step_no i) true))
      (clint_mtime (sys_clint sysp)) (bus_route_step board (MasterHart 0))
      hp sysp [] after sysp.
Proof.
  intros Hprefix Hinitial Hready Hexit Htick Hactual.
  destruct (scalar_exact_board_schedule_replays_register_inputs_with_board_cases initial_ram disk sectors
    s mem inputs rounds sp mp sys h Hprefix Hinitial)
    as (canonical & sysp & hp & observations & Hinputs & Htrace & Hsource & Hlabels & Hmiddle & _).
  destruct (Hready sysp hp Hmiddle)
    as (Hwait & Hpriv & Htw & Hquiet & Hepc & Hstatus & Hmachine & Hvector).
  pose proof Hmiddle as (((_ & _ & Hexact) & _) & Hmemory).
  change (mp = mkSailPhysicalMemory (sys_rom sysp) (sys_ram sysp)) in Hmemory. subst mp.
  destruct (scalar_exact_board_scheduled_wfi_trap_macro_agrees_with_devices sysp hp sp (input_step_no i)
    Hexact Hwait Hpriv Htw Hquiet Hepc Hstatus Hmachine Hvector)
    as (Htrap & (expected & expected_trace & Hrun & Hlabel & Hendpoint & Hcontrols & Htlb & Hdevices) & _).
  rewrite Hexit, Htick in Hactual.
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (Hwaiting & Hend & Hmem & Htrace_eq).
  subst expected expected_trace.
  assert (Hsail : sail_schedule_outcomes handle s mem (inputs ++ [i])
      (rounds ++ [(waiting, sf, mf, trace)])
      (map (fun round => macro_boundary_outcome (fst round)) observations ++ [HTrap false cause tval])).
  { eapply sail_macro_schedule_app_outcomes; [exact Hprefix|exact Hlabels|].
    econstructor; [now rewrite Hexit, Htick|now rewrite Hexit, Hwaiting|constructor]. }
  exists canonical, sysp, hp, observations, (apply_trap hp false cause tval).
  split; [exact Hinputs|]. split; [exact Htrace|]. split; [exact Hsource|].
  split; [exact Hmiddle|]. split; [exact Hsail|]. split; [exact Hwaiting|].
  split; [exact Hmem|]. split; [exact Hendpoint|].
  split; [exact Hcontrols|]. split; [exact Htlb|]. split; [exact Hdevices|].
  exact (direct_hart_macro_reproduced_by_relaxed_steps _ _ _ _ _ _ _ _ _ Htrap).
Qed.
End RegisterForcedWfi.

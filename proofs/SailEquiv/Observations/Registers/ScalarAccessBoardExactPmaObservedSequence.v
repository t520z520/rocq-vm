(** * Lift witnessed exact-boundary reflections to finite Sail schedules *)
From Stdlib Require Import List Relations Relation_Operators.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro MacroSchedule
  SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardRelatedReplay.

Import ListNotations.

Theorem realize_exact_board_boundary_covered_sail_schedule `{FloatOps}
    ram_size (maintained : SysState -> HartState -> ST.regstate -> Prop) admissible
    (match_one : forall i sys h s waiting s' mem' trace,
      R_scalar_exact_board_boundary ram_size sys h s ->
      maintained sys h s ->
      admissible i s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) ->
      sail_macro_step (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
        (input_step_no i) (input_exit_wait i) (input_tick i)
        s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting s' mem' trace ->
      input_exit_wait i = false /\ macro_ticks_once i /\
      exists sys1 h1 s1 waiting1 trace1,
        clos_refl_trans SysState
          (fun before after => sys_step (sail_rva20s64_board_config ram_size)
            before EvSilent after) sys sys1 /\
        sail_macro_step (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
          (input_step_no i) false (fun _ => true)
          s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting1 s1
          (mkSailPhysicalMemory (sys_rom sys1) (sys_ram sys1)) trace1 /\
        R_scalar_exact_board_boundary ram_size sys1 h1 s1 /\
        maintained sys1 h1 s1)
    s mem inputs boundaries sf memf :
  sail_macro_schedule (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
    admissible s mem inputs boundaries sf memf ->
  forall sys h,
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    R_scalar_exact_board_boundary ram_size sys h s ->
    maintained sys h s ->
    exists sysf hf,
      scalar_board_related_sail_replay
        (sail_rva20s64_board_config ram_size)
        (fun sys h s =>
          R_scalar_exact_board_boundary ram_size sys h s /\ maintained sys h s)
        sys h s inputs boundaries sysf hf /\
      R_scalar_exact_board_boundary ram_size sysf hf sf /\
      maintained sysf hf sf /\
      memf = mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf).
Proof.
  intros Hschedule sys h Hmem Hboundary Hinvariant.
  assert (Hmatch : forall i sys0 h0 s0 waiting s' mem' trace,
      (R_scalar_exact_board_boundary ram_size sys0 h0 s0 /\ maintained sys0 h0 s0) ->
      admissible i s0 (mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0)) ->
      sail_macro_step (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
        (input_step_no i) (input_exit_wait i) (input_tick i)
        s0 (mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0)) waiting s' mem' trace ->
      input_exit_wait i = false /\ macro_ticks_once i /\
      exists sys1 h1 s1 waiting1 trace1,
        clos_refl_trans SysState
          (fun before after => sys_step (sail_rva20s64_board_config ram_size)
            before EvSilent after) sys0 sys1 /\
        sail_macro_step (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
          (input_step_no i) false (fun _ => true)
          s0 (mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0)) waiting1 s1
          (mkSailPhysicalMemory (sys_rom sys1) (sys_ram sys1)) trace1 /\
        (R_scalar_exact_board_boundary ram_size sys1 h1 s1 /\ maintained sys1 h1 s1)).
  { intros i sys0 h0 s0 waiting s' mem' trace [Hboundary0 Hinvariant0] Hadmissible Hrun.
    destruct (match_one i sys0 h0 s0 waiting s' mem' trace
      Hboundary0 Hinvariant0 Hadmissible Hrun)
      as (Hexit & Htick & sys1 & h1 & s1 & waiting1 & trace1
        & Hsource & Hcanonical & Hboundary1 & Hinvariant1).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, s1, waiting1, trace1.
    exact (conj Hsource (conj Hcanonical (conj Hboundary1 Hinvariant1))).
  }
  destruct (realize_covered_sail_board_schedule_related
    (sail_rva20s64_board_config ram_size)
    (fun sys0 h0 s0 =>
      R_scalar_exact_board_boundary ram_size sys0 h0 s0 /\ maintained sys0 h0 s0)
    admissible Hmatch s mem inputs boundaries sf memf Hschedule sys h Hmem
    (conj Hboundary Hinvariant))
    as (sysf & hf & Hreplay & [Hfinal Hinvariant_final] & Hmem_final).
  exists sysf, hf. exact (conj Hreplay (conj Hfinal (conj Hinvariant_final Hmem_final))).
Qed.

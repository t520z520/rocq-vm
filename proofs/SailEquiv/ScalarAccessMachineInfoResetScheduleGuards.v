(** ID CSR guards persist across an explicit Sail macro schedule. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamWriteAdapter SailMacro MacroSchedule
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardTraceRegisterFrame ScalarAccessMachineInfoRead ScalarAccessMarchidRead
  ScalarAccessMachineInfoResetGuards.

Import ListNotations.
Open Scope Z_scope.

Section MachineInfoScheduleGuards.
Context `{FloatOps}.

Local Definition info_schedule_board := ScalarAccessMachineInfoResetGuards.info_board.
Local Definition info_schedule_cfg := ScalarAccessMachineInfoResetGuards.info_cfg.
Local Definition info_schedule_handle := sail_scalar_physical_effects info_schedule_board.

Definition scalar_board_machine_info_trace_frames (boundary : bool * ST.regstate *
    SailPhysicalMemory * list SailEvent) : Prop :=
  let '(_, _, _, trace) := boundary in
  Forall (sail_event_preserves_register mvendorid_read_reg) trace /\
  Forall (sail_event_preserves_register marchid_read_reg) trace /\
  Forall (sail_event_preserves_register mimpid_read_reg) trace /\
  Forall (sail_event_preserves_register mconfigptr_read_reg) trace.

Theorem scalar_board_machine_info_guards_preserved_by_schedule
    admissible s mem inputs boundaries sf memf :
  sail_macro_schedule info_schedule_handle admissible s mem inputs boundaries sf memf ->
  Forall scalar_board_machine_info_trace_frames boundaries ->
  mvendorid_read_matches_config info_schedule_cfg s ->
  ST.register_lookup marchid_read_reg s = cfg_marchid info_schedule_cfg ->
  mimpid_read_matches_config info_schedule_cfg s ->
  mconfigptr_read_matches_config s ->
  mvendorid_read_matches_config info_schedule_cfg sf /\
  ST.register_lookup marchid_read_reg sf = cfg_marchid info_schedule_cfg /\
  mimpid_read_matches_config info_schedule_cfg sf /\
  mconfigptr_read_matches_config sf.
Proof.
  intros Hschedule.
  induction Hschedule as [s mem | s mem i waiting s1 mem1 trace inputs boundaries sf memf
    Hadmissible Hstep Htail IH]; intros Hframes Hvendor Harch Himp Hptr.
  - exact (conj Hvendor (conj Harch (conj Himp Hptr))).
  - inversion Hframes as [|frame frames Hframe Hframes_tail]; subst.
    cbn [scalar_board_machine_info_trace_frames] in Hframe.
    destruct Hframe as [Hvendor_frame [Harch_frame [Himp_frame Hptr_frame]]].
    pose proof (scalar_board_machine_info_guards_preserved_by_macro
      (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting s1 mem1 trace Hvendor Harch Himp Hptr Hstep
      Hvendor_frame Harch_frame Himp_frame Hptr_frame)
      as [Hvendor1 [Harch1 [Himp1 Hptr1]]].
    exact (IH Hframes_tail Hvendor1 Harch1 Himp1 Hptr1).
Qed.

Theorem scalar_board_reset_machine_info_guards_preserved_by_schedule
    admissible s0 mem0 inputs boundaries sf memf :
  s0 = ScalarAccessMachineInfoResetGuards.info_reset ->
  sail_macro_schedule info_schedule_handle admissible s0 mem0
    inputs boundaries sf memf ->
  Forall scalar_board_machine_info_trace_frames boundaries ->
  mvendorid_read_matches_config info_schedule_cfg sf /\
  ST.register_lookup marchid_read_reg sf = cfg_marchid info_schedule_cfg /\
  mimpid_read_matches_config info_schedule_cfg sf /\
  mconfigptr_read_matches_config sf.
Proof.
  intros Hreset Hschedule Hframes.
  destruct scalar_board_reset_machine_info_guards as (Hvendor & Harch & Himp & Hptr).
  rewrite <- Hreset in Hvendor, Harch, Himp, Hptr.
  exact (scalar_board_machine_info_guards_preserved_by_schedule
    admissible s0 mem0 inputs boundaries sf memf Hschedule Hframes Hvendor Harch Himp Hptr).
Qed.

End MachineInfoScheduleGuards.

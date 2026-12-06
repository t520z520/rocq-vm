(** * Preserve the clock-filter relation across actual scalar-board schedules *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro ClockBridge
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule SailBoardInputs ClintEquiv_Profile
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls
  ScalarAccessBoardTranslationProfile ScalarAccessBoardReplay ScalarAccessBoardClockProfile
  IrqEquivUpdateFull.

Import ListNotations.
Open Scope Z_scope.

(** Only the counter-filter controls need to be stable. Instruction
    families that update other controls can still use this relation. *)
Definition scalar_board_counter_filter_frame (s s' : ST.regstate) : Prop :=
  ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s' =
    ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s /\
  ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s' =
    ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s.

Lemma scalar_board_counter_filter_frame_from_controls s s' :
  scalar_board_controls_preserved s s' -> scalar_board_counter_filter_frame s s'.
Proof.
  intro Hframe. split; apply Hframe;
    unfold scalar_board_control_registers; simpl; tauto.
Qed.

Lemma scalar_board_counter_filter_frame_clear s s' :
  scalar_board_counter_filter_frame s s' ->
  scalar_board_clock_filters_clear s ->
  scalar_board_clock_filters_clear s'.
Proof. intros [Hcycle Hretire] [Hzero_c Hzero_r]. split; congruence. Qed.

(** Existing family proofs can discharge their explicit filter-bit
    premises at the sampled or translated state using this frame. *)
Theorem scalar_board_clock_bits_after_frame s s' priv :
  scalar_board_clock_filters_clear s ->
  scalar_board_counter_filter_frame s s' ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s')
    priv = ('b"0") /\
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s')
    priv = ('b"0").
Proof.
  intros Hzero Hframe. apply scalar_board_clock_filter_bits_clear.
  now apply (scalar_board_counter_filter_frame_clear s s').
Qed.

Lemma scalar_board_clock_filters_after_sampling s :
  scalar_board_clock_filters_clear s ->
  scalar_board_clock_filters_clear (sample_retirement_state (sail_mip_before_callback s)).
Proof.
  intro Hzero. eapply scalar_board_clock_filters_preserved;
    [exact (scalar_board_controls_through_irq_sample s) | exact Hzero].
Qed.

Lemma scalar_board_counter_filter_frame_tick s :
  scalar_board_counter_filter_frame s (tick_clock_state s).
Proof. split; apply tick_clock_lookup_other; reflexivity. Qed.

Theorem scalar_board_clock_bits_after_sampling s priv :
  scalar_board_clock_filters_clear s ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg)
    (sample_retirement_state (sail_mip_before_callback s))) priv = ('b"0") /\
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg)
    (sample_retirement_state (sail_mip_before_callback s))) priv = ('b"0").
Proof.
  intro Hzero. apply scalar_board_clock_filter_bits_clear.
  now apply scalar_board_clock_filters_after_sampling.
Qed.

Section ClockedBoard.
Context `{FloatOps}.

Record scalar_board_clocked_macro_execution (board : VirtBoardConfig) (step_no : Z)
    (sys : SysState) (h : HartState) (s : ST.regstate)
    (sys' : SysState) (h' : HartState) (s' : ST.regstate) : Prop := {
  scalar_clocked_macro_execution :
    scalar_board_macro_execution board step_no sys h s sys' h' s';
  scalar_clocked_macro_counter_frame : scalar_board_counter_filter_frame s s'
}.

Theorem scalar_board_clocked_macro_from_controls board step_no sys h s sys' h' s' :
  scalar_board_macro_execution board step_no sys h s sys' h' s' ->
  scalar_board_controls_preserved s s' ->
  scalar_board_clocked_macro_execution board step_no sys h s sys' h' s'.
Proof.
  intros Hrun Hcontrols. constructor; [exact Hrun |].
  now apply scalar_board_counter_filter_frame_from_controls.
Qed.

Theorem scalar_board_clocked_macro_preserves_boundary board step_no sys h s sys' h' s' :
  scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' ->
  R_scalar_board_clock_boundary sys h s ->
  R_scalar_board_clock_boundary sys' h' s'.
Proof.
  intros [Hmacro Hframe] [Hbefore Hzero].
  split.
  - exact (scalar_macro_execution_boundary _ _ _ _ _ _ _ _ Hmacro Hbefore).
  - exact (scalar_board_counter_filter_frame_clear _ _ Hframe Hzero).
Qed.

Inductive scalar_board_clocked_macro_chain (board : VirtBoardConfig) :
    Z -> SysState -> HartState -> ST.regstate ->
    SysState -> HartState -> ST.regstate -> Prop :=
| ScalarClockedChainDone step_no sys h s :
    scalar_board_clocked_macro_chain board step_no sys h s sys h s
| ScalarClockedChainNext step_no sys h s sys1 h1 s1 sys2 h2 s2 :
    scalar_board_clocked_macro_execution board step_no sys h s sys1 h1 s1 ->
    scalar_board_clocked_macro_chain board (step_no + 1) sys1 h1 s1 sys2 h2 s2 ->
    scalar_board_clocked_macro_chain board step_no sys h s sys2 h2 s2.

Theorem scalar_board_clocked_macro_chain_sound board step_no sys h s sys' h' s' :
  scalar_board_clocked_macro_chain board step_no sys h s sys' h' s' ->
  R_scalar_board_clock_boundary sys h s ->
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
  R_scalar_board_clock_boundary sys' h' s' /\
  exists inputs boundaries,
    sail_macro_schedule (sail_scalar_physical_effects board)
      (fun input registers _ =>
        macro_clock_inputs_agree input registers /\ scalar_board_clock_filters_clear registers)
      s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
      inputs boundaries s' (mkSailPhysicalMemory (sys_rom sys') (sys_ram sys')).
Proof.
  induction 1 as [step_no sys h s | step_no sys h s sys1 h1 s1 sys2 h2 s2 Hhead Hrest IH];
    intro Hboundary.
  - split; [apply rt_refl |]. split; [exact Hboundary |].
    exists [], []. constructor.
  - pose proof (scalar_board_clocked_macro_preserves_boundary _ _ _ _ _ _ _ _
      Hhead Hboundary) as Hmiddle.
    destruct (IH Hmiddle) as (Htail & Hfinal & inputs & boundaries & Hschedule).
    destruct Hhead as [[Hpath (waiting & trace & Hrun) _] _].
    split; [eapply rt_trans; [exact Hpath | exact Htail] |].
    split; [exact Hfinal |].
    destruct Hboundary as [Hboundary Hzero].
    set (input := {| input_irqs := derive_irqs board sys 0;
      input_mtime := clint_mtime (sys_clint sys); input_step_no := step_no;
      input_exit_wait := false; input_tick := fun _ => true |}).
    assert (Hclock : macro_clock_inputs_agree input s).
    { split; [intros []; reflexivity |].
      symmetry. exact (R_clint_mtime _ _
        (sail_board_clint_agrees _ _ (scalar_boundary_devices_related _ _ _ Hboundary))). }
    exists (input :: inputs),
      ((waiting, s1, mkSailPhysicalMemory (sys_rom sys1) (sys_ram sys1), trace) :: boundaries).
    eapply SailScheduleNext; [exact (conj Hclock Hzero) | exact Hrun | exact Hschedule].
Qed.

(** The same invariant supports replay of a supplied generated schedule.
    Per-instruction matching supplies just the two-register frame. *)
Theorem realize_clock_covered_sail_board_schedule (board : VirtBoardConfig) admissible
    (match_one : forall i sys h s waiting s' mem' trace,
      R_scalar_board_clock_boundary sys h s ->
      admissible i s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) ->
      sail_macro_step (sail_scalar_physical_effects board)
        (input_step_no i) (input_exit_wait i) (input_tick i)
        s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting s' mem' trace ->
      input_exit_wait i = false /\ macro_ticks_once i /\
      exists sys1 h1 s1,
        scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys1 h1 s1)
    s mem inputs boundaries sf memf :
  sail_macro_schedule (sail_scalar_physical_effects board) admissible
    s mem inputs boundaries sf memf ->
  forall sys h,
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    R_scalar_board_clock_boundary sys h s ->
    exists sysf hf,
      scalar_board_realizes_sail_schedule board sys h s inputs boundaries sysf hf /\
      R_scalar_board_clock_boundary sysf hf sf /\
      memf = mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf).
Proof.
  intros Hschedule sys h Hmem [Hboundary Hzero].
  assert (Hmatch : forall i sys0 h0 s0 waiting s' mem' trace,
    R_scalar_board_boundary sys0 h0 s0 -> scalar_board_clock_filters_clear s0 ->
    admissible i s0 (mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0)) ->
    sail_macro_step (sail_scalar_physical_effects board)
      (input_step_no i) (input_exit_wait i) (input_tick i)
      s0 (mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0)) waiting s' mem' trace ->
    input_exit_wait i = false /\ macro_ticks_once i /\
    exists sys1 h1 s1,
      scalar_board_macro_execution board (input_step_no i) sys0 h0 s0 sys1 h1 s1 /\
      scalar_board_clock_filters_clear s1).
  { intros i sys0 h0 s0 waiting s' mem' trace Hrel0 Hzero0 Hadmissible Hrun.
    destruct (match_one i sys0 h0 s0 waiting s' mem' trace (conj Hrel0 Hzero0) Hadmissible Hrun)
      as (Hexit & Htick & sys1 & h1 & s1 & Hmacro & Hframe).
    split; [exact Hexit |]. split; [exact Htick |].
    exists sys1, h1, s1. split; [exact Hmacro |].
    exact (scalar_board_counter_filter_frame_clear _ _ Hframe Hzero0). }
  destruct (realize_covered_sail_board_schedule_with_invariant board admissible
    (fun _ _ => scalar_board_clock_filters_clear) Hmatch s mem inputs boundaries sf memf
    Hschedule sys h Hmem Hboundary Hzero)
    as (sysf & hf & Hreplay & Hfinal & Hfinal_zero & Hfinal_mem).
  exists sysf, hf. exact (conj Hreplay (conj (conj Hfinal Hfinal_zero) Hfinal_mem)).
Qed.
End ClockedBoard.

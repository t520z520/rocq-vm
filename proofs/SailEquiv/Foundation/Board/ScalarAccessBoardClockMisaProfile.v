(** * MISA and clock controls at covered scalar-board boundaries *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro ClockBridge
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  IrqEquivTimerProfile IrqEquivUpdateFull BoardMisaPreservation
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardInitialBare ScalarAccessBoardReplay ScalarAccessBoardMisaProfile
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule.

Open Scope Z_scope.

Definition R_scalar_board_reachable_profile sys h s : Prop :=
  R_scalar_board_clock_boundary sys h s /\ sys_misa_profile sys.

Definition scalar_board_profile_misa_guards s : Prop :=
  scalar_sail_misa_bit_enabled s Sail._get_Misa_A /\
  scalar_sail_misa_bit_enabled s Sail._get_Misa_B /\
  scalar_sail_misa_bit_enabled s Sail._get_Misa_C /\
  scalar_sail_misa_bit_enabled s Sail._get_Misa_D /\
  scalar_sail_misa_bit_enabled s Sail._get_Misa_F /\
  scalar_sail_misa_bit_enabled s Sail._get_Misa_I /\
  scalar_sail_misa_bit_enabled s Sail._get_Misa_M /\
  scalar_sail_misa_bit_enabled s Sail._get_Misa_S /\
  scalar_sail_misa_bit_enabled s Sail._get_Misa_U.

Theorem scalar_board_reachable_profile_from_reset ram_size ram disk sectors :
  4 <= ram_size <= 0x80000000 ->
  R_scalar_board_reachable_profile (scalar_board_reset_sys ram_size ram disk sectors)
    scalar_board_reset_hart (scalar_board_reset_sail_state ram_size).
Proof.
  intro Hsize. split.
  - now apply scalar_board_clock_boundary_from_reset.
  - unfold scalar_board_reset_sys. apply reset_system_misa_profile.
Qed.

Lemma scalar_board_reachable_profile_misa sys h s :
  R_scalar_board_reachable_profile sys h s ->
  ST.register_lookup sail_r_misa s = rva20s64_misa.
Proof.
  intros [[Hboundary _] Hmisa].
  exact (scalar_board_misa_matches_platform sys h s Hboundary Hmisa).
Qed.

Theorem scalar_board_reachable_profile_guards sys h s :
  R_scalar_board_reachable_profile sys h s ->
  scalar_board_clock_filters_clear s /\ scalar_board_profile_misa_guards s.
Proof.
  intro Hprofile. split.
  - exact (proj2 (proj1 Hprofile)).
  - apply scalar_board_misa_extension_bits.
    now apply (scalar_board_reachable_profile_misa sys h s).
Qed.

Theorem scalar_board_reachable_profile_sampled_guards sys h s :
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  R_scalar_board_reachable_profile sys h s ->
  scalar_board_clock_filters_clear sampled /\ scalar_board_profile_misa_guards sampled.
Proof.
  intros sampled Hprofile. split.
  - exact (scalar_board_clock_filters_after_sampling s (proj2 (proj1 Hprofile))).
  - apply scalar_board_misa_extension_bits. unfold sampled.
    rewrite scalar_board_misa_at_retirement_sample.
    now apply (scalar_board_reachable_profile_misa sys h s).
Qed.

Section Reachability.
Context `{FloatOps}.

Lemma scalar_board_silent_schedule_preserves_misa board sys sys' :
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' ->
  sys_misa_profile sys ->
  sys_misa_profile sys'.
Proof.
  induction 1 as [before after Hstep | before | before middle after _ IH1 _ IH2];
    intro Hmisa.
  - exact (sys_step_preserves_misa board before EvSilent after Hstep Hmisa).
  - exact Hmisa.
  - apply IH2. now apply IH1.
Qed.

Theorem scalar_board_reachable_profile_after_silent_reset ram_size ram disk sectors sys h s :
  clos_refl_trans SysState
    (fun before after => sys_step (sail_rva20s64_board_config ram_size) before EvSilent after)
    (scalar_board_reset_sys ram_size ram disk sectors) sys ->
  R_scalar_board_clock_boundary sys h s ->
  R_scalar_board_reachable_profile sys h s.
Proof.
  intros Hpath Hclock. split; [exact Hclock |].
  eapply scalar_board_silent_schedule_preserves_misa; [exact Hpath |].
  unfold scalar_board_reset_sys. apply reset_system_misa_profile.
Qed.

Theorem scalar_board_clocked_macro_preserves_reachable_profile board step_no sys h s sys' h' s' :
  scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' ->
  R_scalar_board_reachable_profile sys h s ->
  R_scalar_board_reachable_profile sys' h' s'.
Proof.
  intros Hstep [Hclock Hmisa]. split.
  - exact (scalar_board_clocked_macro_preserves_boundary _ _ _ _ _ _ _ _ Hstep Hclock).
  - apply (scalar_board_silent_schedule_preserves_misa board sys sys'); [|exact Hmisa].
    destruct Hstep as [Hmacro _].
    exact (scalar_macro_execution_schedule _ _ _ _ _ _ _ _ Hmacro).
Qed.

Theorem scalar_board_clocked_chain_preserves_reachable_profile board step_no sys h s sys' h' s' :
  scalar_board_clocked_macro_chain board step_no sys h s sys' h' s' ->
  R_scalar_board_reachable_profile sys h s ->
  R_scalar_board_reachable_profile sys' h' s' /\
  scalar_board_profile_misa_guards s'.
Proof.
  intro Hchain.
  induction Hchain as [step_no sys h s | step_no sys h s sys1 h1 s1 sys2 h2 s2 Hhead Htail IH];
    intro Hprofile.
  - split; [exact Hprofile |].
    exact (proj2 (scalar_board_reachable_profile_guards sys h s Hprofile)).
  - apply IH.
    exact (scalar_board_clocked_macro_preserves_reachable_profile
      board step_no sys h s sys1 h1 s1 Hhead Hprofile).
Qed.

(** The matcher receives all nine decoder guards and the clock-filter
    invariant at each round. The existing replay theorem still supplies
    the exact generated traces and resulting source schedule. *)
Theorem realize_reachable_profile_sail_board_schedule (board : VirtBoardConfig) admissible
    (match_one : forall i sys h s waiting s' mem' trace,
      R_scalar_board_reachable_profile sys h s ->
      scalar_board_profile_misa_guards s ->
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
    R_scalar_board_reachable_profile sys h s ->
    exists sysf hf,
      scalar_board_realizes_sail_schedule board sys h s inputs boundaries sysf hf /\
      R_scalar_board_reachable_profile sysf hf sf /\
      scalar_board_profile_misa_guards sf /\
      memf = mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf).
Proof.
  intros Hschedule sys h Hmem [[Hboundary Hzero] Hmisa].
  set (invariant := fun sys (_ : HartState) s =>
    scalar_board_clock_filters_clear s /\ sys_misa_profile sys).
  assert (Hmatch : forall i sys0 h0 s0 waiting s' mem' trace,
    R_scalar_board_boundary sys0 h0 s0 -> invariant sys0 h0 s0 ->
    admissible i s0 (mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0)) ->
    sail_macro_step (sail_scalar_physical_effects board)
      (input_step_no i) (input_exit_wait i) (input_tick i)
      s0 (mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0)) waiting s' mem' trace ->
    input_exit_wait i = false /\ macro_ticks_once i /\
    exists sys1 h1 s1,
      scalar_board_macro_execution board (input_step_no i) sys0 h0 s0 sys1 h1 s1 /\
      invariant sys1 h1 s1).
  { intros i sys0 h0 s0 waiting s' mem' trace Hrel0 [Hzero0 Hmisa0] Hadmissible Hrun.
    pose proof (conj (conj Hrel0 Hzero0) Hmisa0 : R_scalar_board_reachable_profile sys0 h0 s0)
      as Hprofile0.
    destruct (scalar_board_reachable_profile_guards sys0 h0 s0 Hprofile0) as [_ Hguards].
    destruct (match_one i sys0 h0 s0 waiting s' mem' trace Hprofile0 Hguards Hadmissible Hrun)
      as (Hexit & Htick & sys1 & h1 & s1 & Hmacro).
    pose proof (scalar_board_clocked_macro_preserves_reachable_profile
      board (input_step_no i) sys0 h0 s0 sys1 h1 s1 Hmacro Hprofile0)
      as [[_ Hzero1] Hmisa1].
    split; [exact Hexit |]. split; [exact Htick |].
    exists sys1, h1, s1. split.
    - exact (scalar_clocked_macro_execution _ _ _ _ _ _ _ _ Hmacro).
    - exact (conj Hzero1 Hmisa1). }
  destruct (realize_covered_sail_board_schedule_with_invariant board admissible invariant
    Hmatch s mem inputs boundaries sf memf Hschedule sys h Hmem Hboundary
    (conj Hzero Hmisa))
    as (sysf & hf & Hreplay & Hfinal & [Hfinal_zero Hfinal_misa] & Hfinal_mem).
  pose proof (conj (conj Hfinal Hfinal_zero) Hfinal_misa
    : R_scalar_board_reachable_profile sysf hf sf) as Hprofile_final.
  exists sysf, hf. split; [exact Hreplay |]. split; [exact Hprofile_final |].
  split; [|exact Hfinal_mem].
  exact (proj2 (scalar_board_reachable_profile_guards sysf hf sf Hprofile_final)).
Qed.
End Reachability.

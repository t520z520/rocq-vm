(** * Replay scalar-board schedules with a related load reservation *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule WfiBoundary
  ActualResetRHart BoardMisaPreservation ScalarAccessBoardInitialBare ScalarAccessBoardBoundary
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardReplay
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule
  ScalarAccessBoardClockMisaProfile ScalarAccessBoardBeforeFetchClockMisa
  ScalarAccessSourceBoardMacro ScalarAccessBoardICacheEviction BoardCurrentPcAlignment
  DirectRelaxedBoard LrScEquiv ScalarAccessBoardReservationProfile.

Open Scope Z_scope.

Section ReservationReplay.
Context `{FloatOps} (ram_size : Z) (ram : RamState)
  (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config ram_size.
Local Definition reset := scalar_board_reset_sys ram_size ram disk sectors.
Local Definition reset_sail := scalar_board_reset_sail_state ram_size.
Local Definition board_reachable sys :=
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    reset sys.
Local Definition selected_irq sys h :=
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_active_board_reservation_coverage : Prop :=
  forall step_no sys h s,
    board_reachable sys ->
    R_scalar_board_reservation_boundary sys h s ->
    hart_wait h = false ->
    selected_irq sys h = None ->
    exists sys' h' s',
      scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
      R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.

Local Lemma scalar_board_reachable_after_silent sys sys' :
  board_reachable sys ->
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' ->
  board_reachable sys'.
Proof.
  intros Hreach Hsteps. unfold board_reachable in Hreach |- *.
  eapply rt_trans; [exact Hreach |].
  clear Hreach.
  induction Hsteps as [a b Hstep | a | a b c _ Hleft _ Hright].
  - apply rt_step. now exists EvSilent.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

(** Replay can choose a silent source eviction before an active instruction.
    The Sail macro and all devices therefore stay at the same starting state. *)
Theorem scalar_active_board_reservation_empty_icache_suffices
    (match_empty : forall step_no sys h s,
      board_reachable sys ->
      R_scalar_board_reservation_boundary sys h s ->
      hart_wait h = false ->
      selected_irq sys h = None ->
      hart_icache h = ∅ ->
      exists sys' h' s',
        scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
        R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s') :
  scalar_active_board_reservation_coverage.
Proof.
  intros step_no sys h s Hreach [[[Hboundary Hzero] Hmisa] Hreservation] Hwait Hnone.
  assert (Hsubset : ∅ ⊆ hart_icache h) by apply map_empty_subseteq.
  set (h0 := set_icache h ∅).
  set (sys0 := scalar_source_board h0 sys (sys_ram sys)).
  destruct (scalar_sail_board_icache_eviction ram_size sys h s ∅ Hsubset Hboundary)
    as (Hevict & Hbound0).
  change (sys_step board sys EvSilent sys0) in Hevict.
  pose proof (rt_step SysState (fun before after => sys_step board before EvSilent after)
    sys sys0 Hevict) as Hsilent.
  pose proof (scalar_board_reachable_after_silent sys sys0 Hreach Hsilent) as Hreach0.
  pose proof (scalar_board_silent_schedule_preserves_misa board sys sys0 Hsilent Hmisa) as Hmisa0.
  assert (Hprofile0 : R_scalar_board_reservation_boundary sys0 h0 s).
  { split.
    - exact (conj (conj Hbound0 Hzero) Hmisa0).
    - exact Hreservation. }
  destruct (match_empty step_no sys0 h0 s Hreach0 Hprofile0 Hwait Hnone eq_refl)
    as (sys' & h' & s' & [Hmacro Hframe] & Hsaved').
  exists sys', h', s'. split; [|exact Hsaved'].
  constructor; [|exact Hframe].
  exact (scalar_sail_board_macro_after_icache_eviction ram_size step_no sys h s ∅
    sys' h' s' Hsubset Hboundary Hmacro).
Qed.

Theorem scalar_board_match_from_active_reservation_coverage :
  scalar_active_board_reservation_coverage ->
  forall step_no sys h s,
    board_reachable sys ->
    R_scalar_board_reservation_boundary sys h s ->
    R_wfi_boundary h s ->
    exists sys' h' s',
      scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
      R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros Hactive step_no sys h s Hreach [Hprofile Hreservation] Hsaved.
  assert (Hbound := proj1 (proj1 Hprofile)).
  pose proof (scalar_boundary_hart0 _ _ _ Hbound) as Hlookup.
  assert (Hlegal : legalize_epc (hart_pc h) = hart_pc h).
  { unfold board_reachable, reset, scalar_board_reset_sys in Hreach.
    exact (reachable_board_current_pc_legal board ActualResetRHart.reset_pc
      (nil : list byte) ram disk sectors sys 0%nat h eq_refl Hreach Hlookup). }
  pose proof (scalar_board_reachable_before_fetch_trap_conditions board ActualResetRHart.reset_pc
    (nil : list byte) ram disk sectors sys h Hreach Hlookup Hlegal) as Htrap.
  assert (Hbefore : hart_wait h = true \/ (exists irq, selected_irq sys h = Some irq) \/
      (hart_wait h = false /\ selected_irq sys h = None)).
  { destruct (hart_wait h) eqn:Hwait; [now left | right].
    destruct (selected_irq sys h) as [irq |]; [left; now exists irq | now right]. }
  destruct Hbefore as [Hwait | [[irq Hselected] | [Hrun Hnone]]].
  - destruct (scalar_sail_board_before_fetch_reservation_macro ram_size sys h s step_no
      Hprofile Hsaved (fun irq _ _ => Htrap irq) (or_introl Hwait))
      as (outcome & h' & s' & trace & _ & _ & _ & Hround & _ & Hsaved' & Hreservation').
    eexists _, h', s'. exact (conj Hround (conj Hsaved' (Hreservation' Hreservation))).
  - assert (Hselected' : exists irq, selected_irq sys h = Some irq) by (now exists irq).
    destruct (scalar_sail_board_before_fetch_reservation_macro ram_size sys h s step_no
      Hprofile Hsaved (fun irq _ _ => Htrap irq) (or_intror Hselected'))
      as (outcome & h' & s' & trace & _ & _ & _ & Hround & _ & Hsaved' & Hreservation').
    eexists _, h', s'. exact (conj Hround (conj Hsaved' (Hreservation' Hreservation))).
  - exact (Hactive step_no sys h s Hreach (conj Hprofile Hreservation) Hrun Hnone).
Qed.

Theorem realize_scalar_board_schedule_from_active_reservation_coverage admissible
    inputs boundaries sf memf :
  4 <= ram_size <= 0x80000000 ->
  scalar_active_board_reservation_coverage ->
  (forall i s mem, admissible i s mem ->
    input_exit_wait i = false /\ macro_ticks_once i) ->
  sail_macro_schedule (sail_scalar_physical_effects board) admissible
    reset_sail (board_memory reset) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_board_realizes_sail_schedule board reset scalar_board_reset_hart reset_sail
      inputs boundaries sysf hf /\
    R_scalar_board_reservation_boundary sysf hf sf /\ R_wfi_boundary hf sf /\
    board_reachable sysf /\ memf = board_memory sysf.
Proof.
  intros Hsize Hactive Hadmissible Hschedule.
  set (invariant := fun sys h s =>
    scalar_board_clock_filters_clear s /\ sys_misa_profile sys /\
    R_wfi_boundary h s /\ R_sail_reservation (hart_reservation h) s /\ board_reachable sys).
  assert (Hmatch : forall i sys h s waiting s' mem' trace,
    R_scalar_board_boundary sys h s -> invariant sys h s ->
    admissible i s (board_memory sys) ->
    sail_macro_step (sail_scalar_physical_effects board)
      (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting s' mem' trace ->
    input_exit_wait i = false /\ macro_ticks_once i /\
    exists sys1 h1 s1,
      scalar_board_macro_execution board (input_step_no i) sys h s sys1 h1 s1 /\
      invariant sys1 h1 s1).
  { intros i sys h s waiting s' mem' trace Hbound [Hzero [Hmisa [Hsaved [Hreservation Hreach]]]] Hadm _.
    destruct (Hadmissible i s (board_memory sys) Hadm) as [Hexit Htick].
    pose proof (conj (conj Hbound Hzero) Hmisa : R_scalar_board_reachable_profile sys h s)
      as Hprofile.
    destruct (scalar_board_match_from_active_reservation_coverage Hactive (input_step_no i) sys h s
      Hreach (conj Hprofile Hreservation) Hsaved)
      as (sys1 & h1 & s1 & Hround & Hsaved' & Hreservation').
    pose proof (scalar_board_clocked_macro_preserves_reachable_profile
      board (input_step_no i) sys h s sys1 h1 s1 Hround Hprofile)
      as [[_ Hzero1] Hmisa1].
    pose proof (scalar_clocked_macro_execution _ _ _ _ _ _ _ _ Hround) as Hmacro.
    pose proof (scalar_macro_execution_schedule _ _ _ _ _ _ _ _ Hmacro) as Hsource.
    split; [exact Hexit |]. split; [exact Htick |].
    exists sys1, h1, s1. split; [exact Hmacro |].
    split; [exact Hzero1 |]. split; [exact Hmisa1 |]. split; [exact Hsaved' |].
    split; [exact Hreservation'|].
    exact (scalar_board_reachable_after_silent sys sys1 Hreach Hsource). }
  destruct (scalar_board_reservation_boundary_from_reset ram_size ram disk sectors Hsize)
    as [[[Hbound Hzero] Hmisa] Hreservation].
  assert (Hinitial : invariant reset scalar_board_reset_hart reset_sail).
  { split; [exact Hzero |]. split; [exact Hmisa |]. split.
    - apply R_wfi_boundary_active. reflexivity.
    - split; [exact Hreservation | apply rt_refl]. }
  destruct (realize_covered_sail_board_schedule_with_invariant board admissible invariant
    Hmatch reset_sail (board_memory reset) inputs boundaries sf memf Hschedule
    reset scalar_board_reset_hart eq_refl Hbound Hinitial)
    as (sysf & hf & Hreplay & Hboundf & [Hzero_f [Hmisa_f [Hsaved_f [Hreservation_f Hreach_f]]]] & Hmem).
  exists sysf, hf. split; [exact Hreplay |].
  split; [exact (conj (conj (conj Hboundf Hzero_f) Hmisa_f) Hreservation_f)|].
  exact (conj Hsaved_f (conj Hreach_f Hmem)).
Qed.
Theorem realize_scalar_board_schedule_in_relaxed_board_from_active_reservation_coverage admissible
    inputs boundaries sf memf :
  4 <= ram_size <= 0x80000000 ->
  scalar_active_board_reservation_coverage ->
  (forall i s mem, admissible i s mem ->
    input_exit_wait i = false /\ macro_ticks_once i) ->
  sail_macro_schedule (sail_scalar_physical_effects board) admissible
    reset_sail (board_memory reset) inputs boundaries sf memf ->
  exists sysf hf,
    clos_refl_trans SysState (relaxed_sail_board_step board) reset sysf /\
    R_scalar_board_reservation_boundary sysf hf sf /\ R_wfi_boundary hf sf /\
    memf = board_memory sysf.
Proof.
  intros Hsize Hactive Hadm Hschedule.
  destruct (realize_scalar_board_schedule_from_active_reservation_coverage admissible
    inputs boundaries sf memf Hsize Hactive Hadm Hschedule)
    as (sysf & hf & Hreplay & Hprofile & Hsaved & _ & Hmemory).
  exists sysf, hf. split; [|exact (conj Hprofile (conj Hsaved Hmemory))].
  exact (scalar_board_replay_has_relaxed_source_schedule board reset scalar_board_reset_hart
    reset_sail inputs boundaries sysf hf eq_refl Hreplay).
Qed.
End ReservationReplay.

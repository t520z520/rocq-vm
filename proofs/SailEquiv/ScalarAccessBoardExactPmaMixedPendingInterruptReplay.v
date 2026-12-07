(** * Add source-selected pending interrupts to mixed reset replay *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule DirectRelaxedBoard ICacheBoundary
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardRelatedReplay
  ScalarAccessBoardMachinePmmLegalize ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMixedWaitingReplay
  ScalarAccessBoardExactPmaObservedPendingInterrupt.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ExactBoardActualReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_actual_macro_matcher
    (admissible : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop) : Prop :=
  forall i sys h s waiting final final_mem trace,
    boundary sys h s ->
    admissible i s (board_memory sys) ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting final final_mem trace ->
    exists sys' h',
      clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
      boundary sys' h' final /\ final_mem = board_memory sys'.

Theorem scalar_exact_board_replay_actual_schedule admissible s mem inputs boundaries sf memf :
  scalar_exact_board_actual_macro_matcher admissible ->
  sail_macro_schedule handle admissible s mem inputs boundaries sf memf ->
  forall sys h,
    mem = board_memory sys -> boundary sys h s ->
    exists sysf hf,
      scalar_board_related_sail_replay board boundary sys h s inputs boundaries sysf hf /\
      boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intro Hmatch.
  induction 1 as [s mem | s mem i waiting final final_mem trace inputs boundaries sf memf
    Hadmit Hrun Hrest IH]; intros sys h Hmem Hboundary.
  - exists sys, h. split; [constructor|now split].
  - subst mem.
    destruct (Hmatch i sys h s waiting final final_mem trace Hboundary Hadmit Hrun)
      as (sys' & h' & Hsource & Hnext & Hmemory).
    destruct (IH sys' h' Hmemory Hnext) as (sysf & hf & Hreplay & Hfinal & Hfinal_mem).
    exists sysf, hf. split; [|exact (conj Hfinal Hfinal_mem)].
    rewrite Hmemory in Hrun |- *.
    exact (ScalarBoardRelatedReplayNext board boundary sys h s i waiting sys' h' final trace
      inputs boundaries sysf hf Hsource Hrun Hnext Hreplay).
Qed.

Theorem scalar_exact_board_replay_actual_schedule_from_reset admissible inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_actual_macro_matcher admissible ->
  sail_macro_schedule handle admissible s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_board_related_sail_replay board boundary sys0 h0 s0 inputs boundaries sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hmatch Hschedule.
  assert (Hinitial : boundary sys0 h0 s0).
  { split.
    - split; [apply rt_refl|]. split; [apply icache_byte_matches_ram_empty|].
      apply scalar_exact_board_boundary_from_reset. lia.
    - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000). }
  destruct (scalar_exact_board_replay_actual_schedule admissible s0 (board_memory sys0)
    inputs boundaries sf memf Hmatch Hschedule sys0 h0 eq_refl Hinitial)
    as (sysf & hf & Hreplay & Hboundary & Hmemory).
  exists sysf, hf. split; [exact Hreplay|]. split; [|now split].
  exact (scalar_board_related_replay_has_relaxed_source_schedule board
    boundary sys0 h0 s0 inputs boundaries sysf hf eq_refl Hreplay).
Qed.

Definition scalar_exact_board_mixed_waiting_interrupt_admissible i s mem : Prop :=
  scalar_exact_board_mixed_waiting_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_pending_interrupt_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_mixed_waiting_interrupt_matcher :
  scalar_exact_board_actual_macro_matcher scalar_exact_board_mixed_waiting_interrupt_admissible.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary [Hwaiting | Hinterrupt] Hrun.
  - exact (scalar_exact_board_mixed_waiting_round initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hwaiting Hrun).
  - exact (scalar_exact_board_observed_pending_interrupt_input_round initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hinterrupt Hrun).
Qed.

Theorem scalar_exact_board_replay_mixed_waiting_interrupt_schedule_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_mixed_waiting_interrupt_admissible
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_board_related_sail_replay board boundary sys0 h0 s0 inputs boundaries sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  exact (scalar_exact_board_replay_actual_schedule_from_reset
    scalar_exact_board_mixed_waiting_interrupt_admissible inputs boundaries sf memf
    scalar_exact_board_mixed_waiting_interrupt_matcher Hschedule).
Qed.

End ExactBoardActualReplay.

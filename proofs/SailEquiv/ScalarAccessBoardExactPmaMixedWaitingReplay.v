(** * Add automatic WFI idle and wake rounds to mixed reset replay *)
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
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMixedComputedDataTrapReplay
  ScalarAccessBoardExactPmaRawRamOutcomeSchedule ScalarAccessBoardExactPmaMixedComputedFramedTraps
  ScalarAccessBoardExactPmaObservedWfiRound.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section MixedWaitingReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_mixed_waiting_admissible i s mem : Prop :=
  scalar_exact_board_mixed_computed_data_trap_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_wfi_input i s mem \/
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_mixed_waiting_round i sys h s waiting final final_mem trace :
  boundary sys h s ->
  scalar_exact_board_mixed_waiting_admissible i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h',
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    boundary sys' h' final /\ final_mem = board_memory sys'.
Proof.
  intros Hboundary [Hcomputed | [Hwaiting | Hframed]] Hactual.
  - exact (scalar_exact_board_mixed_computed_data_trap_round initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hcomputed Hactual).
  - destruct (scalar_exact_board_observed_wfi_round initial_ram disk sectors i sys h s
      waiting final final_mem trace Hboundary Hwaiting Hactual)
      as (sys' & h' & outcome & _ & _ & Hsteps & Hnext & Hmem).
    exists sys', h'. exact (conj Hsteps (conj Hnext Hmem)).
  - apply (scalar_exact_board_mixed_computed_data_trap_round initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary); [|exact Hactual].
    now apply scalar_exact_board_mixed_computed_data_trap_admits_framed.
Qed.

Theorem scalar_exact_board_replay_mixed_waiting_schedule s mem inputs boundaries sf memf :
  sail_macro_schedule handle scalar_exact_board_mixed_waiting_admissible
    s mem inputs boundaries sf memf ->
  forall sys h,
    mem = board_memory sys -> boundary sys h s ->
    exists sysf hf,
      scalar_board_related_sail_replay board boundary sys h s inputs boundaries sysf hf /\
      boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  induction 1 as [s mem | s mem i waiting final final_mem trace inputs boundaries sf memf
    Hadmit Hrun Hrest IH]; intros sys h Hmem Hboundary.
  - exists sys, h. split; [constructor|now split].
  - subst mem.
    destruct (scalar_exact_board_mixed_waiting_round i sys h s waiting final final_mem trace
      Hboundary Hadmit Hrun) as (sys' & h' & Hsource & Hnext & Hmemory).
    destruct (IH sys' h' Hmemory Hnext) as (sysf & hf & Hreplay & Hfinal & Hfinal_mem).
    exists sysf, hf. split; [|exact (conj Hfinal Hfinal_mem)].
    rewrite Hmemory in Hrun |- *.
    exact (ScalarBoardRelatedReplayNext board boundary sys h s i waiting sys' h' final trace
      inputs boundaries sysf hf Hsource Hrun Hnext Hreplay).
Qed.

Theorem scalar_exact_board_replay_mixed_waiting_schedule_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_mixed_waiting_admissible
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_board_related_sail_replay board boundary sys0 h0 s0 inputs boundaries sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  assert (Hinitial : boundary sys0 h0 s0).
  { split.
    - split; [apply rt_refl|]. split; [apply icache_byte_matches_ram_empty|].
      apply scalar_exact_board_boundary_from_reset. lia.
    - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000). }
  destruct (scalar_exact_board_replay_mixed_waiting_schedule s0 (board_memory sys0)
    inputs boundaries sf memf Hschedule sys0 h0 eq_refl Hinitial)
    as (sysf & hf & Hreplay & Hboundary & Hmemory).
  exists sysf, hf. split; [exact Hreplay|]. split; [|now split].
  exact (scalar_board_related_replay_has_relaxed_source_schedule board
    boundary sys0 h0 s0 inputs boundaries sysf hf eq_refl Hreplay).
Qed.

End MixedWaitingReplay.

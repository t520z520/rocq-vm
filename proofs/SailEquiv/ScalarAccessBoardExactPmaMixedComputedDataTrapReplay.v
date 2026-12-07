(** * Replay mixed reset schedules with computed LOAD and STORE trap geometry *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule DirectRelaxedBoard
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardRelatedReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMixedRawTrapRoutesReplay
  ScalarAccessBoardExactPmaPagedLoadComputedRoutes ScalarAccessBoardExactPmaRawComputedSplitStoreTrap
  ScalarAccessBoardExactPmaRawComputedSplitStoreTrapActive.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section MixedComputedDataTrapReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.
Local Definition prior := scalar_exact_board_mixed_raw_trap_routes_admissible initial_ram disk sectors.

Definition scalar_exact_board_mixed_computed_data_trap_admissible i s mem : Prop :=
  prior i s mem \/
  scalar_exact_board_observed_raw_paged_load_trap_from_computed_routes_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_raw_computed_split_store_trap_auto_active_input initial_ram disk sectors i s mem.

Local Lemma scalar_exact_board_mixed_computed_data_trap_resolves_routes i s mem :
  scalar_exact_board_mixed_computed_data_trap_admissible i s mem ->
  prior i s mem.
Proof.
  intros [Hprior | [Hload | Hstore]].
  - exact Hprior.
  - right. left. now apply scalar_exact_board_raw_paged_load_computed_routes_implies_controls_input.
  - right. right. left.
    apply scalar_exact_board_raw_computed_split_store_implies_accepted_ram_input.
    now apply scalar_exact_board_observed_raw_computed_split_store_trap_auto_active_accepted.
Qed.

Theorem scalar_exact_board_mixed_computed_data_trap_round i sys h s waiting final final_mem trace :
  boundary sys h s ->
  scalar_exact_board_mixed_computed_data_trap_admissible i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h',
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    boundary sys' h' final /\
    final_mem = board_memory sys'.
Proof.
  intros Hboundary Hadmissible Hactual.
  exact (scalar_exact_board_mixed_raw_trap_routes_round initial_ram disk sectors
    i sys h s waiting final final_mem trace Hboundary
    (scalar_exact_board_mixed_computed_data_trap_resolves_routes _ _ _ Hadmissible) Hactual).
Qed.

Local Lemma scalar_exact_board_mixed_computed_data_trap_schedule_resolves_routes
    s mem inputs boundaries sf memf :
  sail_macro_schedule handle scalar_exact_board_mixed_computed_data_trap_admissible
    s mem inputs boundaries sf memf ->
  sail_macro_schedule handle prior s mem inputs boundaries sf memf.
Proof.
  intro Hschedule.
  induction Hschedule as [s mem | s mem i waiting final final_mem trace
      inputs boundaries sf' memf' Hadmissible Hrun Hrest IH].
  - constructor.
  - econstructor.
    + exact (scalar_exact_board_mixed_computed_data_trap_resolves_routes i s mem Hadmissible).
    + exact Hrun.
    + exact IH.
Qed.

Theorem scalar_exact_board_replay_mixed_computed_data_trap_schedule_from_reset
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_mixed_computed_data_trap_admissible
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_board_related_sail_replay board boundary sys0 h0 s0 inputs boundaries sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  exact (scalar_exact_board_replay_mixed_raw_trap_routes_from_reset initial_ram disk sectors
    inputs boundaries sf memf
    (scalar_exact_board_mixed_computed_data_trap_schedule_resolves_routes s0
      (board_memory sys0) inputs boundaries sf memf Hschedule)).
Qed.

End MixedComputedDataTrapReplay.

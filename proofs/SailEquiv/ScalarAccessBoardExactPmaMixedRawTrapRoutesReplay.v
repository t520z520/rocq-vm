(** * Add raw LOAD and split STORE trap routes to mixed reset replay *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule DirectRelaxedBoard
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardRelatedReplay
  ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ScalarAccessBoardExactPmaRawStoreProtectionOutcomeSchedule
  ScalarAccessBoardExactPmaRawSplitStoreProtectionOutcomeSchedule
  ScalarAccessBoardExactPmaRawDataTrapOutcomeSchedule
  ScalarAccessBoardExactPmaRawServedDataTrapOutcomeSchedule
  ScalarAccessBoardExactPmaRawDecodedDataTrapOutcomeSchedule
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaPagedLoadTrapWithControlsSchedule
  ScalarAccessBoardExactPmaRawBareAlignedLoadTrapInput
  ScalarAccessBoardExactPmaRawSplitStoreTrapFromAcceptedRam.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section MixedRawTrapRoutesReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_mixed_raw_trap_routes_admissible i s mem : Prop :=
  scalar_exact_board_mixed_raw_data_trap_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_raw_paged_load_trap_with_controls_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_raw_split_store_trap_from_accepted_ram_routes_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_raw_bare_aligned_load_trap_input initial_ram disk sectors i s mem.

(** Each new raw guard supplies an existing framed RAM trap round. Carry it
    through the framed arm of the mixed replay's existing raw matcher. *)
Local Lemma scalar_exact_board_mixed_raw_trap_routes_use_framed_matcher i s mem :
  scalar_exact_board_mixed_raw_trap_routes_admissible i s mem ->
  scalar_exact_board_mixed_raw_data_trap_admissible initial_ram disk sectors i s mem.
Proof.
  intros [Hmixed | Htraps]; [exact Hmixed|].
  assert (Hframed : scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem).
  { destruct Htraps as [Hload | [Hstore | Hbare_load]].
    - now apply scalar_exact_board_observed_raw_paged_load_trap_with_controls_is_framed.
    - now apply scalar_exact_board_observed_raw_split_store_trap_from_accepted_ram_routes_is_framed.
    - now apply scalar_exact_board_observed_raw_bare_aligned_load_trap_is_framed. }
  unfold scalar_exact_board_mixed_raw_data_trap_admissible.
  right. left.
  unfold scalar_exact_board_ram_outcome_schedule_with_raw_data_traps_input.
  left.
  unfold scalar_exact_board_ram_outcome_schedule_with_served_data_traps_input.
  left.
  unfold scalar_exact_board_ram_outcome_schedule_with_data_trap_input.
  left.
  unfold scalar_exact_board_ram_outcome_schedule_with_split_store_protection_input.
  left.
  unfold scalar_exact_board_ram_outcome_schedule_with_store_protection_input.
  left.
  unfold scalar_exact_board_raw_ram_outcome_schedule_input.
  now right.
Qed.

Theorem scalar_exact_board_mixed_raw_trap_routes_round i sys h s waiting final final_mem trace :
  boundary sys h s ->
  scalar_exact_board_mixed_raw_trap_routes_admissible i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h',
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    boundary sys' h' final /\
    final_mem = board_memory sys'.
Proof.
  intros Hboundary Hadmissible Hactual.
  exact (scalar_exact_board_mixed_raw_data_trap_round initial_ram disk sectors
    i sys h s waiting final final_mem trace Hboundary
    (scalar_exact_board_mixed_raw_trap_routes_use_framed_matcher _ _ _ Hadmissible) Hactual).
Qed.

Local Lemma scalar_exact_board_mixed_raw_trap_routes_schedule_use_framed_matcher
    s mem inputs boundaries sf memf :
  sail_macro_schedule handle scalar_exact_board_mixed_raw_trap_routes_admissible
    s mem inputs boundaries sf memf ->
  sail_macro_schedule handle
    (scalar_exact_board_mixed_raw_data_trap_admissible initial_ram disk sectors)
    s mem inputs boundaries sf memf.
Proof.
  intro Hschedule.
  induction Hschedule as [s mem | s mem i waiting final final_mem trace
      inputs boundaries sf' memf' Hadmissible Hrun Hrest IH].
  - constructor.
  - econstructor.
    + exact (scalar_exact_board_mixed_raw_trap_routes_use_framed_matcher i s mem Hadmissible).
    + exact Hrun.
    + exact IH.
Qed.

Theorem scalar_exact_board_replay_mixed_raw_trap_routes_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_mixed_raw_trap_routes_admissible
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_board_related_sail_replay board boundary sys0 h0 s0 inputs boundaries sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  exact (scalar_exact_board_replay_mixed_raw_data_trap_schedule_from_reset
    initial_ram disk sectors inputs boundaries sf memf
    (scalar_exact_board_mixed_raw_trap_routes_schedule_use_framed_matcher s0
      (board_memory sys0) inputs boundaries sf memf Hschedule)).
Qed.

End MixedRawTrapRoutesReplay.

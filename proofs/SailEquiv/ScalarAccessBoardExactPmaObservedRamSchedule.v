(** * Replay finite mixed ordinary RAM retirements from the exact board reset *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro MacroSchedule RamWriteAdapter
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  DirectRelaxedBoard ICacheBoundary ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardClockSchedule
  ScalarAccessPointerMask ScalarAccessBoardControls ScalarAccessBoardMachinePmmLegalize
  ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaObservedRamRound
  ScalarAccessBoardExactPmaReachableStoreReflect.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section RamSchedules.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

(** Coverage is checked against the actual per-round witness and the
    corresponding source boundary. In particular a STORE's committed RAM
    is the input RAM for the next observed round. *)
Definition scalar_exact_board_observed_ram_schedule_input_with_cache_policy
    (policy : scalar_exact_board_ram_store_cache_policy) i s mem : Prop :=
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    scalar_exact_board_observed_ram_round_covered_with_cache_policy policy i sys h s waiting trace.

Definition scalar_exact_board_observed_ram_schedule_input i s mem : Prop :=
  scalar_exact_board_observed_ram_schedule_input_with_cache_policy
    scalar_exact_board_ram_store_icache_disjoint i s mem.

Inductive scalar_exact_board_realizes_observed_ram_schedule :
    SysState -> HartState -> ST.regstate ->
    list macro_input -> list (bool * ST.regstate * SailPhysicalMemory * list SailEvent) ->
    SysState -> HartState -> Prop :=
| ScalarExactRamScheduleDone sys h s :
    scalar_exact_board_realizes_observed_ram_schedule sys h s [] [] sys h
| ScalarExactRamScheduleNext sys h s i waiting sys1 h1 s1 trace txns inputs boundaries sysf hf :
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) h1 (sys_ram sys1) ->
    sail_macro_observes_hart_outcome handle (input_step_no i) false s
      (board_memory sys) waiting trace HRetired ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting s1 (board_memory sys1) trace ->
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys1 h1 s1 ->
    boundary sys1 h1 s1 ->
    scalar_board_controls_preserved s s1 ->
    scalar_exact_board_realizes_observed_ram_schedule sys1 h1 s1 inputs boundaries sysf hf ->
    scalar_exact_board_realizes_observed_ram_schedule sys h s (i :: inputs)
      ((waiting, s1, board_memory sys1, trace) :: boundaries) sysf hf.

Theorem scalar_exact_board_replay_observed_ram_schedule_with_cache_policy
    (policy : scalar_exact_board_ram_store_cache_policy) s mem inputs boundaries sf memf :
  scalar_exact_board_ram_store_cache_policy_sound policy ->
  sail_macro_schedule handle (scalar_exact_board_observed_ram_schedule_input_with_cache_policy policy)
    s mem inputs boundaries sf memf ->
  forall sys h, mem = board_memory sys -> boundary sys h s -> scalar_pmm_disabled s PrivM ->
  exists sysf hf,
    scalar_exact_board_realizes_observed_ram_schedule sys h s inputs boundaries sysf hf /\
    boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  intro Hsound.
  induction 1 as [s mem | s mem i waiting s1 mem1 trace inputs boundaries sf memf
    Hadmit Hrun Htail IH]; intros sys h Hmem Hinvariant Hmachine.
  - exists sys, h. split; [constructor|exact (conj Hinvariant (conj Hmachine Hmem))].
  - subst mem.
    pose proof (Hadmit sys h waiting s1 mem1 trace eq_refl Hinvariant Hrun) as Hcover.
    destruct (scalar_exact_board_match_observed_ram_round_with_cache_policy
      policy initial_ram disk sectors
      i sys h s waiting s1 mem1 trace Hsound Hinvariant Hmachine Hcover Hrun)
      as (_ & _ & sys1 & h1 & txns & Hsource & Hclock & Hnext & _ & Hmem1 & Hcontrols).
    destruct Hcover as (_ & _ & Hretired & _).
    pose proof (scalar_board_machine_pmm_disabled_of_controls s s1 Hcontrols Hmachine) as Hmachine_next.
    destruct (IH sys1 h1 Hmem1 Hnext Hmachine_next)
      as (sysf & hf & Hreplay & Hfinal & Hmachine_final & Hfinal_mem).
    exists sysf, hf. split; [|exact (conj Hfinal (conj Hmachine_final Hfinal_mem))].
    rewrite Hmem1 in Hrun |- *.
    exact (ScalarExactRamScheduleNext sys h s i waiting sys1 h1 s1 trace txns inputs boundaries
      sysf hf Hsource Hretired Hrun Hclock Hnext Hcontrols Hreplay).
Qed.

Theorem scalar_exact_board_replay_observed_ram_schedule_from_reset_with_cache_policy
    (policy : scalar_exact_board_ram_store_cache_policy) inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_ram_store_cache_policy_sound policy ->
  sail_macro_schedule handle (scalar_exact_board_observed_ram_schedule_input_with_cache_policy policy)
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_exact_board_realizes_observed_ram_schedule sys0 h0 s0 inputs boundaries sysf hf /\
    boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hsound Hschedule.
  apply (scalar_exact_board_replay_observed_ram_schedule_with_cache_policy
    policy s0 (board_memory sys0) inputs boundaries sf memf Hsound Hschedule sys0 h0 eq_refl).
  - split; [apply rt_refl|].
    split; [apply icache_byte_matches_ram_empty|].
    apply scalar_exact_board_boundary_from_reset. lia.
  - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000).
Qed.

Theorem scalar_exact_board_replay_observed_ram_schedule s mem inputs boundaries sf memf :
  sail_macro_schedule handle scalar_exact_board_observed_ram_schedule_input
    s mem inputs boundaries sf memf ->
  forall sys h, mem = board_memory sys -> boundary sys h s -> scalar_pmm_disabled s PrivM ->
  exists sysf hf,
    scalar_exact_board_realizes_observed_ram_schedule sys h s inputs boundaries sysf hf /\
    boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  exact (scalar_exact_board_replay_observed_ram_schedule_with_cache_policy
    scalar_exact_board_ram_store_icache_disjoint s mem inputs boundaries sf memf
    scalar_exact_board_ram_store_icache_disjoint_sound).
Qed.

Theorem scalar_exact_board_replay_observed_ram_schedule_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_observed_ram_schedule_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_exact_board_realizes_observed_ram_schedule sys0 h0 s0 inputs boundaries sysf hf /\
    boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  exact (scalar_exact_board_replay_observed_ram_schedule_from_reset_with_cache_policy
    scalar_exact_board_ram_store_icache_disjoint inputs boundaries sf memf
    scalar_exact_board_ram_store_icache_disjoint_sound).
Qed.

Theorem scalar_exact_board_observed_ram_schedule_is_relaxed sys h s inputs boundaries sysf hf :
  scalar_exact_board_realizes_observed_ram_schedule sys h s inputs boundaries sysf hf ->
  clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  induction 1 as [sys h s | sys h s i waiting sys1 h1 s1 trace txns inputs boundaries sysf hf
    _ _ _ [[Hsilent _ _] _] _ _ _ IH].
  - apply rt_refl.
  - eapply rt_trans; [|exact IH].
    apply sail_board_silent_schedule_in_relaxed_board; [reflexivity|exact Hsilent].
Qed.
End RamSchedules.

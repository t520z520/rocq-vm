(** * Transport actual TOR schedules to register-sampled clock inputs *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators Logic.FunctionalExtensionality.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome SailScheduleDeterminism ScheduledOutcomeUniqueness MacroScheduleTwoWayReplay DirectRelaxedBoard
  ScalarAccessBoardExactPmaClockedSourceSchedule ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaBeforeInstructionReplay ScalarAccessBoardExactPmaUpperSchedule
  ScalarAccessBoardExactPmaObservedPmpaddrIndexedWriteFetch
  ScalarAccessBoardExactPmaObservedPmpcfgWriteFetch ScalarAccessBoardExactPmaObservedEpcWrite
  ScalarAccessBoardExactPmaObservedXret ScalarAccessBoardExactPmaObservedPrivPmpFault
  ICacheBoundary ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardMachinePmmLegalize ScalarAccessExactBoardRegisterInput
  ScalarAccessExactBoardRegisterReplay ScalarAccessExactBoardRegisterReplayBeforeInstruction
  ScalarAccessExactBoardRelaxedTraceReplay ScalarAccessExactBoardPmpTorFetchOnlyPhases
  ScalarAccessExactBoardResetPmpTorImage ScalarAccessExactBoardResetPmpTorSchedule
  ScalarAccessExactBoardResetPmpTorFetchOnlySchedule ScalarAccessExactBoardResetPmpTorTypedSchedule
  ScalarAccessExactBoardPmpTorReplayPhases ScalarAccessPmpSlot16 ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardPmpTorOutcomes.
From RocqVMProofs.SailEquiv Require ScalarAccessBoardExactPmaFetchOnlyReplay.

Open Scope Z_scope.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Lemma scalar_exact_board_tor_fetch_only_input_transport i j s mem :
  scalar_board_run_inputs_agree i j ->
  scalar_exact_board_tor_fetch_only_input i s mem ->
  scalar_exact_board_tor_fetch_only_input j s mem.
Proof.
  destruct i as [irqs mt no exit tick], j as [irqs' mt' no' exit' tick'].
  intros (Hno & Hexit & Htick) Hadmit.
  cbn in Hno, Hexit, Htick. subst no' exit' tick'.
  exact Hadmit.
Qed.

Lemma scalar_exact_board_tor_fetch_only_input_run_flags i s mem :
  scalar_exact_board_tor_fetch_only_input i s mem ->
  input_exit_wait i = false /\ input_tick i = (fun _ => true).
Proof.
  intros [Hupper | [Haddress | [Hconfig | [Hepc | [Hxret | Hdenied]]]]].
  - destruct Hupper as (Hexit & Htick & _).
    split; [exact Hexit|]. apply functional_extensionality. exact Htick.
  - destruct Haddress as (_ & Hexit & Htick & _). exact (conj Hexit Htick).
  - destruct Hconfig as (Hexit & Htick & _). exact (conj Hexit Htick).
  - destruct Hepc as (Hexit & Htick & _). exact (conj Hexit Htick).
  - destruct Hxret as (Hexit & Htick & _). exact (conj Hexit Htick).
  - destruct Hdenied as (Hexit & Htick & _). exact (conj Hexit Htick).
Qed.

Section TorRegisterReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Local Notation replay_case :=
  (scalar_exact_board_register_board_before_instruction_replay_case
    initial_ram disk sectors scalar_exact_board_tor_fetch_only_input).

Theorem scalar_exact_board_tor_schedule_admits_register_replay
    s mem inputs rounds sf mf :
  sail_macro_schedule handle scalar_exact_board_tor_fetch_only_input s mem inputs rounds sf mf ->
  sail_macro_schedule handle replay_case s mem inputs rounds sf mf.
Proof.
  induction 1 as [s mem | s mem i waiting si mi trace inputs rounds sf mf Hadmit Hrun Hrest IH].
  - constructor.
  - econstructor; [|exact Hrun|exact IH].
    destruct (scalar_exact_board_tor_fetch_only_input_run_flags i s mem Hadmit) as (Hexit & Htick).
    split; [exact Hexit|]. split; [exact Htick|].
    right. split; [reflexivity|]. split; [intro waiting_state; reflexivity|].
    intros sys h w final final_mem trace' execution info Hmem Hboundary Hactual Hobs.
    apply (scalar_exact_board_tor_fetch_only_input_transport i
      (scalar_exact_board_register_input s (input_step_no i)) s mem); [|exact Hadmit].
    exact (conj eq_refl (conj Hexit Htick)).
Qed.
End TorRegisterReplay.

Section ConcreteTorRegisterReplay.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Notation ram := scalar_reset_pmp_tor_image.
Local Notation sys0 := (scalar_board_reset_sys 0x80000000 ram disk sectors).
Local Notation s0 := (scalar_configure_exact_board_pma 0x80000000
  (scalar_board_reset_sail_state 0x80000000)).
Local Notation mem0 := (ScalarAccessBoardExactPmaFetchOnlyReplay.board_memory sys0).
Local Notation inputs := (scalar_reset_pmp_tor_inputs disk sectors).
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary ram disk sectors).

Theorem scalar_exact_board_reset_pmp_tor_replays_register_inputs :
  exists rounds trapped canonical sysf hf observations,
    let labels := map (fun round => macro_boundary_outcome (fst round)) observations in
    labels = scalar_reset_pmp_tor_expected_outcomes /\
    Forall2 scalar_board_run_inputs_agree canonical inputs /\
    scalar_exact_board_relaxed_trace_schedule sys0 scalar_board_reset_hart observations sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys0, scalar_board_reset_hart)
      canonical labels (sysf, hf) /\
    sail_schedule_outcomes handle s0 mem0 inputs rounds labels /\
    boundary (sysf, hf) trapped mem0 /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf.
Proof.
  destruct (scalar_exact_board_reset_pmp_tor_fetch_only_schedule disk sectors) as (rounds & trapped & Hrun).
  pose proof (scalar_exact_board_tor_schedule_admits_register_replay ram disk sectors
    s0 mem0 inputs rounds trapped mem0 Hrun) as Hregister.
  assert (Hinitial : boundary (sys0, scalar_board_reset_hart) s0 mem0).
  { split; [|reflexivity]. split.
    - split; [apply rt_refl|].
      split; [apply icache_byte_matches_ram_empty|].
      apply scalar_exact_board_boundary_from_reset. lia.
    - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000). }
  destruct (scalar_exact_board_schedule_replays_register_inputs ram disk sectors
    _ s0 mem0 inputs rounds trapped mem0 sys0 scalar_board_reset_hart
    (scalar_exact_board_register_board_before_instruction_tor_matcher ram disk sectors)
    Hregister Hinitial) as (canonical & sysf & hf & observations & Hreplay).
  destruct (scalar_exact_board_reset_pmp_tor_typed_schedule disk sectors)
    as (typed_rounds & typed_trap & Htyped_run & Htyped_outcomes).
  destruct (sail_macro_schedule_deterministic handle scalar_exact_board_tor_fetch_only_input
    (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
      scalar_exact_board_tor_replay_input ram disk sectors i s m /\
      scalar_pmp_slot16_round_safe 0x80000000 i s m)
    s0 mem0 inputs rounds trapped mem0 typed_rounds typed_trap mem0 Hrun Htyped_run)
    as (Hrounds & _ & _).
  subst typed_rounds.
  pose proof Hreplay as (_ & _ & _ & Hactual_labels & _).
  exists rounds, trapped, canonical, sysf, hf, observations.
  split; [|exact Hreplay].
  exact (sail_schedule_outcomes_unique handle s0 mem0 inputs rounds _ _
    Hactual_labels Htyped_outcomes).
Qed.
End ConcreteTorRegisterReplay.

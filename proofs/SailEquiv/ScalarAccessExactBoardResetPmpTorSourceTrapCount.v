(** * Source and Sail retirement counters across the concrete reset TOR trap *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge RamWriteAdapter SailPhysicalBus MacroSchedule SailScheduleDeterminism
  ScheduledOutcomeUniqueness SeqMacroOutcome PCBridge ClockBridge HartStateEquiv
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchOnlyReplay ScalarAccessBoardExactPmaFetchOnlyCut
  ScalarAccessBoardExactPmaSourceLabelledPrefixSafety
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessExactBoardPmpTorReplayPhases ScalarAccessExactBoardPmpTorFetchOnlyPhases
  ScalarAccessExactBoardResetPmpTorImage ScalarAccessExactBoardResetPmpTorSchedule
  ScalarAccessExactBoardResetPmpTorFetchOnlySchedule ScalarAccessExactBoardResetPmpTorCompleteReplay
  ScalarAccessExactBoardResetPmpTorTypedSchedule
  ScalarAccessExactBoardResetPmpTorTrapObservations.

Import ListNotations.
Open Scope Z_scope.

Section TorSourceEndpoint.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Notation ram := scalar_reset_pmp_tor_image.
Local Notation handle := ScalarAccessBoardExactPmaFetchOnlyReplay.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaFetchOnlyReplay.board_memory.
Local Notation sys0 := (scalar_board_reset_sys 0x80000000 ram disk sectors).
Local Notation s0 := (scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000)).
Local Notation mem0 := (board_memory sys0).
Local Notation inputs := (scalar_reset_pmp_tor_inputs disk sectors).

Local Opaque scalar_reset_pmp_tor_image scalar_board_reset_sys scalar_board_reset_sail_state
  scalar_configure_exact_board_pma scalar_exact_board_tor_replay_input.

Local Lemma scalar_tor_cut_of_nth_error {B} n (s st : ST.regstate) (b bt : B)
    (rounds : list (bool * ST.regstate * B * list SailEvent)) waiting trace :
  nth_error rounds n = Some (waiting, st, bt, trace) ->
  sail_prefix_endpoint (S n) s b rounds = (st, bt).
Proof.
  revert s b rounds.
  induction n as [|n IH]; intros s b rounds Hnth;
    destruct rounds as [|[[[first_wait first] first_mem] first_trace] tail]; cbn in Hnth;
    try discriminate.
  - now inversion Hnth.
  - exact (IH first first_mem tail Hnth).
Qed.

Theorem scalar_exact_board_reset_pmp_tor_source_trap_count :
  exists boundaries trapped user user_trace sysp hp sysf hf before after,
    scalar_exact_board_tor_complete_execution disk sectors ram inputs boundaries trapped /\
    nth_error boundaries 4%nat = Some (false, user, mem0, user_trace) /\
    scalar_exact_board_source_labelled_schedule sys0 scalar_board_reset_hart before sysp hp /\
    scalar_exact_board_source_labelled_schedule sysp hp after sysf hf /\
    map (fun round => macro_boundary_outcome (fst round)) before = firstn 5 scalar_reset_pmp_tor_expected_outcomes /\
    map (fun round => macro_boundary_outcome (fst round)) after = skipn 5 scalar_reset_pmp_tor_expected_outcomes /\
    Forall (fun round => snd round = []) (before ++ after) /\
    R_scalar_exact_board_boundary 0x80000000 sysp hp user /\
    R_scalar_exact_board_boundary 0x80000000 sysf hf trapped /\
    sys_ram sysf = ram /\
    hart_pc hf = Z_to_bv 64 0 /\
    csr_minstret (hart_csr hf) = csr_minstret (hart_csr hp).
Proof.
  destruct (scalar_exact_board_reset_pmp_tor_trap_observations disk sectors)
    as (boundaries & trapped & user & user_trace & Hcomplete & Hfifth & Hpc & Hcount).
  pose proof Hcomplete as (sys_old & h_old & observations_old & Hschedule & Houtcomes & _ & Hlabels & _).
  rewrite Hlabels in Houtcomes.
  destruct (scalar_exact_board_reset_pmp_tor_fetch_only_schedule disk sectors) as (fetch_boundaries & fetch_trap & Hfetch).
  destruct (sail_macro_schedule_deterministic handle scalar_exact_board_tor_fetch_only_input
    (scalar_exact_board_tor_replay_input ram disk sectors) s0 mem0 inputs
    fetch_boundaries fetch_trap mem0 boundaries trapped mem0 Hfetch Hschedule)
    as (Hbounds & Hend & _).
  subst fetch_boundaries fetch_trap.
  destruct (scalar_exact_board_replay_fetch_only_cut_from_reset ram disk sectors
    scalar_exact_board_tor_fetch_only_input inputs boundaries trapped mem0
    scalar_reset_pmp_tor_expected_outcomes 5
    (scalar_exact_board_tor_fetch_only_matcher ram disk sectors) Hfetch Houtcomes)
    as (sysp & hp & sysf & hf & before & after & Hbefore & Hafter & Hfirst & Hlast & Hempty & Hcut & Hfinal & Hmem).
  pose proof (scalar_tor_cut_of_nth_error 4%nat s0 user mem0 mem0 boundaries false user_trace Hfifth) as Hendpoint.
  change (sail_prefix_endpoint 5 s0 mem0 boundaries = (user, mem0)) in Hendpoint.
  rewrite Hendpoint in Hcut.
  destruct Hcut as (Hcut & _).
  pose proof (f_equal sail_main_ram Hmem) as Hram.
  change (ram = sys_ram sysf) in Hram.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hcut) as Huser.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hfinal) as Htrapped.
  assert (Hsource_count : csr_minstret (hart_csr hf) = csr_minstret (hart_csr hp)).
  { rewrite (R_hart_minstret _ _ Htrapped), (R_hart_minstret _ _ Huser). exact Hcount. }
  exists boundaries, trapped, user, user_trace, sysp, hp, sysf, hf, before, after.
  split; [exact Hcomplete|]. split; [exact Hfifth|].
  split; [exact Hbefore|]. split; [exact Hafter|].
  split; [exact Hfirst|]. split; [exact Hlast|].
  split; [exact Hempty|]. split; [exact Hcut|].
  split; [exact Hfinal|]. split; [exact (eq_sym Hram)|].
  exact (conj (eq_trans (R_hart_pc _ _ Htrapped) Hpc) Hsource_count).
Qed.
End TorSourceEndpoint.

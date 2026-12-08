(** * Align the actual User fetch and Machine trap at the concrete reset cut *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus SailBoardInputs MacroSchedule SailScheduleDeterminism
  ScheduledOutcomeUniqueness SeqMacroOutcome PCBridge ClockBridge HartStateEquiv BareFetch
  EcallEbreakEquiv MachineRegisterEquiv ScalarAccessPrivPmpDenied
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchOnlyReplay ScalarAccessBoardExactPmaFetchOnlyEndpoint
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessExactBoardPmpTorReplayPhases ScalarAccessExactBoardPmpTorFetchOnlyPhases
  ScalarAccessExactBoardResetPmpTorImage ScalarAccessExactBoardResetPmpTorSchedule
  ScalarAccessExactBoardResetPmpTorFetchOnlySchedule ScalarAccessExactBoardResetPmpTorCompleteReplay
  ScalarAccessExactBoardResetPmpTorTypedSchedule ScalarAccessExactBoardResetPmpTorSetup
  ScalarAccessExactBoardPmpTorUserTail ScalarAccessExactBoardPmpTorOutcomes
  ScalarAccessExactBoardPmpTorPreludePhases ScalarAccessExactBoardResetPmpTorUserDenialCsrs
  ScalarAccessExactBoardResetPmpTorTrapCsrs ScalarAccessExactBoardResetPmpTorSourceTrapCount.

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
  scalar_configure_exact_board_pma sail_scalar_physical_effects sail_rva20s64_board_config
  scalar_exact_board_tor_replay_input.

Theorem scalar_exact_board_reset_pmp_tor_trap_at_source_cut :
  exists boundaries user user_trace trapped sysp hp sysf hf before after,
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
    hart_pc hp = Z_to_bv 64 0x80001000 /\ sail_pc user = Z_to_bv 64 0x80001000 /\
    ram_word32 ram (hart_pc hp) = Z_to_bv 32 0x3a002073 /\
    hart_pc hf = Z_to_bv 64 0 /\ sail_pc trapped = Z_to_bv 64 0 /\
    csr_minstret (hart_csr hf) = csr_minstret (hart_csr hp) /\
    ST.register_lookup sail_minstret_reg trapped = ST.register_lookup sail_minstret_reg user /\
    hart_priv hf = PrivM /\ ST.register_lookup (ST.R_Privilege ST.cur_privilege) trapped = ST.Machine /\
    csr_mepc (hart_csr hf) = Z_to_bv 64 0x80001000 /\
    ST.register_lookup (ST.R_bitvector_64 ST.mepc) trapped = Z_to_bv 64 0x80001000 /\
    csr_mcause (hart_csr hf) = Z_to_bv 64 2 /\
    ST.register_lookup (ST.R_bitvector_64 ST.mcause) trapped = Z_to_bv 64 2 /\
    csr_mtval (hart_csr hf) = Z_to_bv 64 0x3a002073 /\
    ST.register_lookup (ST.R_bitvector_64 ST.mtval) trapped = Z_to_bv 64 0x3a002073.
Proof.
  destruct (scalar_exact_board_reset_pmp_tor_source_trap_count disk sectors)
    as (boundaries & trapped & user & user_trace & sysp & hp & sysf & hf & before & after
      & Hcomplete & Hfifth & Hbefore & Hafter & Hfirst & Hlast & Hempty & Hcut & Hfinal & Hram
      & Hsource_pc & Hcount).
  destruct (scalar_exact_board_reset_pmp_tor_trap_csrs disk sectors)
    as (other_bounds & other_trap & other_user & other_trace & other_sys & other_h & other_obs
      & Hother & Hother_fifth & _ & _ & _ & _ & Hsail_user & Hsail_pc & _ & Hsail_count
      & _ & Hmode & _ & Hepc & _ & Hcause & _ & Hval).
  pose proof Hcomplete as (sys_old & h_old & observations_old & Hschedule & _).
  pose proof Hother as (sys_other & h_other & observations_other & Hschedule_other & _).
  destruct (sail_macro_schedule_deterministic handle
    (scalar_exact_board_tor_replay_input ram disk sectors) (scalar_exact_board_tor_replay_input ram disk sectors)
    s0 mem0 inputs boundaries trapped mem0 other_bounds other_trap mem0 Hschedule Hschedule_other)
    as (Hbounds & Hend & _).
  subst other_bounds other_trap.
  rewrite Hfifth in Hother_fifth.
  assert (Huser_same : other_user = user) by now inversion Hother_fifth.
  subst other_user.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hcut) as Hhart_user.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hfinal) as Hhart.
  pose proof (R_hart_machine_csrs _ _ Hhart) as Hcsr.
  pose proof (R_hart_privilege _ _ Hhart) as Hpriv.
  assert (Hsource_mode : hart_priv hf = PrivM).
  { unfold R_privilege in Hpriv.
    pose proof (eq_trans (eq_sym Hpriv) Hmode) as Htranslated.
    destruct (hart_priv hf); cbn [MachineRegisterEquiv.sail_privilege_of] in Htranslated; congruence. }
  assert (Huser_pc : hart_pc hp = Z_to_bv 64 0x80001000).
  { exact (eq_trans (R_hart_pc _ _ Hhart_user) Hsail_user). }
  assert (Hraw : ram_word32 ram (hart_pc hp) = Z_to_bv 32 0x3a002073).
  { rewrite Huser_pc.
    destruct scalar_reset_pmp_tor_image_fetches as (_ & _ & _ & _ & _ & Hraw).
    change (ram_word32 ram scalar_reset_pmp_user_entry = Z_to_bv 32 0x3a002073).
    rewrite Hraw. apply bv_eq. vm_compute. reflexivity. }
  exists boundaries, user, user_trace, trapped, sysp, hp, sysf, hf, before, after.
  split; [exact Hcomplete|]. split; [exact Hfifth|]. split; [exact Hbefore|]. split; [exact Hafter|].
  split; [exact Hfirst|]. split; [exact Hlast|]. split; [exact Hempty|].
  split; [exact Hcut|]. split; [exact Hfinal|]. split; [exact Hram|].
  split; [exact Huser_pc|]. split; [exact Hsail_user|]. split; [exact Hraw|].
  split; [exact Hsource_pc|]. split; [exact Hsail_pc|].
  split; [exact Hcount|]. split; [exact Hsail_count|].
  split; [exact Hsource_mode|]. split; [exact Hmode|].
  split; [exact (eq_trans (eq_sym (R_mc_mepc _ _ Hcsr)) Hepc)|]. split; [exact Hepc|].
  split; [exact (eq_trans (eq_sym (R_mc_mcause _ _ Hcsr)) Hcause)|]. split; [exact Hcause|].
  exact (conj (eq_trans (eq_sym (R_mc_mtval _ _ Hcsr)) Hval) Hval).
Qed.
End TorSourceEndpoint.

(** * Machine trap CSR agreement after the concrete reset TOR program *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus SailBoardInputs MacroSchedule SailScheduleDeterminism
  ScheduledOutcomeUniqueness SeqMacroOutcome PCBridge ClockBridge HartStateEquiv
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
  ScalarAccessExactBoardResetPmpTorSourceEndpoint.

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
Local Notation input := (fun n => sail_board_macro_input 0x80000000 sys0 n false).
Local Notation inputs := (scalar_reset_pmp_tor_inputs disk sectors).

Local Opaque scalar_reset_pmp_tor_image scalar_board_reset_sys scalar_board_reset_sail_state
  scalar_configure_exact_board_pma sail_scalar_physical_effects sail_rva20s64_board_config
  scalar_exact_board_tor_replay_input.

Theorem scalar_exact_board_reset_pmp_tor_trap_csrs :
  exists boundaries trapped user user_trace sysf hf observations,
    scalar_exact_board_tor_complete_execution disk sectors ram inputs boundaries trapped /\
    nth_error boundaries 4%nat = Some (false, user, mem0, user_trace) /\
    scalar_exact_board_source_labelled_schedule sys0 scalar_board_reset_hart observations sysf hf /\
    map (fun round => macro_boundary_outcome (fst round)) observations = scalar_reset_pmp_tor_expected_outcomes /\
    Forall (fun round => snd round = []) observations /\
    R_scalar_exact_board_boundary 0x80000000 sysf hf trapped /\
    sail_pc user = Z_to_bv 64 0x80001000 /\
    sail_pc trapped = Z_to_bv 64 0 /\
    hart_pc hf = Z_to_bv 64 0 /\
    ST.register_lookup sail_minstret_reg trapped = ST.register_lookup sail_minstret_reg user /\
    hart_priv hf = PrivM /\ ST.register_lookup (ST.R_Privilege ST.cur_privilege) trapped = ST.Machine /\
    csr_mepc (hart_csr hf) = Z_to_bv 64 0x80001000 /\
    ST.register_lookup (ST.R_bitvector_64 ST.mepc) trapped = Z_to_bv 64 0x80001000 /\
    csr_mcause (hart_csr hf) = Z_to_bv 64 2 /\
    ST.register_lookup (ST.R_bitvector_64 ST.mcause) trapped = Z_to_bv 64 2 /\
    csr_mtval (hart_csr hf) = Z_to_bv 64 0x3a002073 /\
    ST.register_lookup (ST.R_bitvector_64 ST.mtval) trapped = Z_to_bv 64 0x3a002073.
Proof.
  destruct scalar_reset_pmp_tor_image_fetches as (Hu & Ha & Hc & He & Hr & Hd).
  destruct (scalar_exact_board_reset_pmp_tor_user_denial_csrs ram disk sectors
    (input 1) (input 2) (input 3) (input 4) (input 5)
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hu Ha Hc He Hr Hd)
    as (after_u & after_a & after_c & machine & user & trapped & tu & tr & td &
      HrunU & _ & _ & (_ & ta & HrunA) & (_ & tc & HrunC) & (_ & te & HrunE) &
      _ & HrunR & _ & Huser & _ & HrunD & Hpc & Hcount & Hmode & Hepc & Hcause & Hval).
  set (actual := [(false, after_u, mem0, tu); (false, after_a, mem0, ta);
    (false, after_c, mem0, tc); (false, machine, mem0, te);
    (false, user, mem0, tr); (false, trapped, mem0, td)]).
  assert (Hactual : sail_macro_schedule handle (fun _ _ _ => True) s0 mem0 inputs actual trapped mem0).
  { cbn [scalar_reset_pmp_tor_inputs map]. unfold actual.
    econstructor; [exact I|exact HrunU|].
    econstructor; [exact I|exact HrunA|].
    econstructor; [exact I|exact HrunC|].
    econstructor; [exact I|exact HrunE|].
    econstructor; [exact I|exact HrunR|].
    econstructor; [exact I|exact HrunD|constructor]. }
  destruct (scalar_exact_board_reset_pmp_tor_source_endpoint disk sectors)
    as (boundaries & finished & _ & _ & sysf & hf & observations & Hcomplete & _
      & Hsource & Hlabels & Hempty & Hboundary & _ & Hsource_pc & _ & _).
  pose proof Hcomplete as (sys_old & h_old & observations_old & Hschedule & _).
  destruct (sail_macro_schedule_deterministic handle (fun _ _ _ => True)
    (scalar_exact_board_tor_replay_input ram disk sectors) s0 mem0 inputs
    actual trapped mem0 boundaries finished mem0 Hactual Hschedule) as (Hbounds & Hend & _).
  subst boundaries finished.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (R_hart_machine_csrs _ _ Hhart) as Hcsr.
  pose proof (R_hart_privilege _ _ Hhart) as Hpriv.
  assert (Hsource_mode : hart_priv hf = PrivM).
  { unfold R_privilege in Hpriv.
    pose proof (eq_trans (eq_sym Hpriv) Hmode) as Htranslated.
    destruct (hart_priv hf); cbn [MachineRegisterEquiv.sail_privilege_of] in Htranslated; congruence. }
  change (ST.register_lookup (ST.R_bitvector_64 ST.mcause) trapped = Z_to_bv 64 2) in Hcause.
  change (ST.register_lookup (ST.R_bitvector_64 ST.mtval) trapped =
    zext64 (scalar_priv_pmp_word (PrivPmpCfg false) (Z_to_bv 5 0) (Z_to_bv 5 0) false ST.CSRRS)) in Hval.
  rewrite scalar_tor_denied_probe_tval in Hval.
  exists actual, trapped, user, tr, sysf, hf, observations.
  split; [exact Hcomplete|]. split; [reflexivity|].
  split; [exact Hsource|]. split; [exact Hlabels|]. split; [exact Hempty|].
  split; [exact Hboundary|]. split; [exact Huser|]. split; [exact Hpc|].
  split; [exact Hsource_pc|]. split; [exact Hcount|]. split; [exact Hsource_mode|]. split; [exact Hmode|].
  split; [exact (eq_trans (eq_sym (R_mc_mepc _ _ Hcsr)) Hepc)|]. split; [exact Hepc|].
  split; [exact (eq_trans (eq_sym (R_mc_mcause _ _ Hcsr)) Hcause)|]. split; [exact Hcause|].
  exact (conj (eq_trans (eq_sym (R_mc_mtval _ _ Hcsr)) Hval) Hval).
Qed.
End TorSourceEndpoint.

(** * Cold-reset TOR trap fields at the same synchronized register replay cut *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome SailScheduleDeterminism ClockBridge PCBridge
  HartStateEquiv MachineRegisterEquiv ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaBoundary ScalarAccessExactBoardRegisterReplaySynchronized
  ScalarAccessExactBoardRegisterReplaySynchronizedCut ScalarAccessExactBoardRegisterReplaySynchronizedGenerated
  ScalarAccessExactBoardRegisterReplayTorNoMmio ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessPmpSlot16CertificatesFromTraces
  ScalarAccessExactBoardPmpTorReplayPhases ScalarAccessExactBoardPmpTorOutcomes
  ScalarAccessExactBoardResetPmpTorImage ScalarAccessExactBoardResetPmpTorSchedule ScalarAccessExactBoardResetPmpTorTypedSchedule
  ScalarAccessExactBoardResetPmpTorCompleteReplay ScalarAccessExactBoardResetPmpTorTrapAtCut.
From RocqVMProofs.SailEquiv Require ScalarAccessBoardExactPmaFetchOnlyReplay.

Import ListNotations.
Open Scope Z_scope.

Section TorRegisterReplayTrap.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Notation ram := scalar_reset_pmp_tor_image.
Local Notation sys0 := (scalar_board_reset_sys 0x80000000 ram disk sectors).
Local Notation s0 := (scalar_configure_exact_board_pma 0x80000000
  (scalar_board_reset_sail_state 0x80000000)).
Local Notation mem0 := (ScalarAccessBoardExactPmaFetchOnlyReplay.board_memory sys0).
Local Notation inputs := (scalar_reset_pmp_tor_inputs disk sectors).
Local Notation synchronized := (scalar_exact_board_synchronized_register_schedule ram disk sectors).
Local Definition handle := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000).

Theorem scalar_exact_board_reset_pmp_tor_synchronized_trap_at_cut :
  exists rounds trapped observations sysf hf user user_trace sysp hp,
    synchronized (sys0, scalar_board_reset_hart) s0 mem0 inputs rounds observations (sysf, hf) trapped mem0 /\
    nth_error rounds 4%nat = Some (false, user, mem0, user_trace) /\
    synchronized (sys0, scalar_board_reset_hart) s0 mem0
      (firstn 5 inputs) (firstn 5 rounds) (firstn 5 observations) (sysp, hp) user mem0 /\
    synchronized (sysp, hp) user mem0
      (skipn 5 inputs) (skipn 5 rounds) (skipn 5 observations) (sysf, hf) trapped mem0 /\
    map (fun round => macro_boundary_outcome (fst round)) observations = scalar_reset_pmp_tor_expected_outcomes /\
    Forall (fun round => snd round = []) observations /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked user /\ scalar_pmp_slot16_not_tor_locked trapped /\
    sys_ram sysf = ram /\
    hart_pc hp = Z_to_bv 64 0x80001000 /\ sail_pc user = Z_to_bv 64 0x80001000 /\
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
  destruct (scalar_exact_board_reset_pmp_tor_synchronized_replay_no_mmio disk sectors)
    as (rounds & trapped & sysf & hf & observations & Hsync & Hlabels & Hempty & Hsafe & Hslot & Hram).
  destruct (scalar_exact_board_reset_pmp_tor_trap_at_source_cut disk sectors)
    as (other_rounds & user & user_trace & other_trap & other_sysp & other_hp
      & other_sysf & other_hf & before & after & Hcomplete & Hfifth
      & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsail_user & _ & _ & Hsail_pc
      & _ & Hsail_count & _ & Hsail_mode & _ & Hepc & _ & Hcause & _ & Hval).
  pose proof Hcomplete as (_ & _ & _ & Htyped_run & _).
  pose proof (scalar_exact_board_synchronized_register_schedule_generated_run ram disk sectors
    (sys0, scalar_board_reset_hart) s0 mem0 inputs rounds observations (sysf, hf) trapped mem0 Hsync)
    as Hrun.
  destruct (sail_macro_schedule_deterministic handle (fun _ _ _ => True)
    (scalar_exact_board_tor_replay_input ram disk sectors)
    s0 mem0 inputs rounds trapped mem0 other_rounds other_trap mem0 Hrun Htyped_run)
    as (Hrounds & Htrapped & _).
  subst other_rounds other_trap.
  pose proof (scalar_exact_board_synchronized_register_schedule_cut ram disk sectors
    (sys0, scalar_board_reset_hart) s0 mem0 inputs rounds observations (sysf, hf) trapped mem0 Hsync 5%nat)
    as Hcut.
  rewrite (sail_prefix_endpoint_after_index 4%nat s0 mem0 rounds false user mem0 user_trace Hfifth) in Hcut.
  destruct Hcut as ([sysp hp] & Hprefix & Hsuffix).
  assert (Huser_guard : scalar_pmp_slot16_not_tor_locked user).
  { pose proof (scalar_exact_board_synchronized_register_schedule_generated_run ram disk sectors
      (sys0, scalar_board_reset_hart) s0 mem0 (firstn 5 inputs) (firstn 5 rounds)
      (firstn 5 observations) (sysp, hp) user mem0 Hprefix) as Hprefix_run.
    assert (Hprefix_safe : Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round))
      (firstn 5 rounds)).
    { pose proof Hsafe as Hsplit.
      rewrite <- (firstn_skipn 5 rounds) in Hsplit at 1.
      apply Forall_app in Hsplit as [Hprefix_safe _]. exact Hprefix_safe. }
    pose proof (scalar_exact_board_schedule_certificates_from_slot16_traces 0x80000000
      _ s0 mem0 (firstn 5 inputs) (firstn 5 rounds) user mem0 Hprefix_run Hprefix_safe) as Hcertificates.
    destruct (scalar_exact_board_schedule_from_reset_with_slot16_round_certificates 0x80000000
      _ mem0 (firstn 5 inputs) (firstn 5 rounds) user mem0 Hcertificates) as (_ & _ & Hguard).
    exact Hguard. }
  destruct (scalar_exact_board_synchronized_register_schedule_projects ram disk sectors
    (sys0, scalar_board_reset_hart) s0 mem0 (firstn 5 inputs) (firstn 5 rounds)
    (firstn 5 observations) (sysp, hp) user mem0 Hprefix)
    as (_ & _ & _ & (((_ & _ & Hprefix_exact) & _) & _)).
  destruct (scalar_exact_board_synchronized_register_schedule_projects ram disk sectors
    (sys0, scalar_board_reset_hart) s0 mem0 inputs rounds observations (sysf, hf) trapped mem0 Hsync)
    as (_ & _ & _ & (((_ & _ & Hfinal_exact) & _) & _)).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hprefix_exact) as Huser.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hfinal_exact) as Htrap.
  pose proof (R_hart_machine_csrs _ _ Htrap) as Hcsr.
  assert (Hsource_mode : hart_priv hf = PrivM).
  { pose proof (R_hart_privilege _ _ Htrap) as Hrelated.
    unfold R_privilege in Hrelated.
    pose proof (eq_trans (eq_sym Hrelated) Hsail_mode) as Hmode.
    destruct (hart_priv hf); cbn [MachineRegisterEquiv.sail_privilege_of] in Hmode; congruence. }
  exists rounds, trapped, observations, sysf, hf, user, user_trace, sysp, hp.
  split; [exact Hsync|]. split; [exact Hfifth|]. split; [exact Hprefix|]. split; [exact Hsuffix|].
  split; [exact Hlabels|]. split; [exact Hempty|]. split; [exact Hsafe|].
  split; [exact Huser_guard|]. split; [exact Hslot|]. split; [exact Hram|].
  split; [exact (eq_trans (R_hart_pc _ _ Huser) Hsail_user)|]. split; [exact Hsail_user|].
  split; [exact (eq_trans (R_hart_pc _ _ Htrap) Hsail_pc)|]. split; [exact Hsail_pc|].
  split.
  { exact (eq_trans (R_hart_minstret _ _ Htrap)
      (eq_trans Hsail_count (eq_sym (R_hart_minstret _ _ Huser)))). }
  split; [exact Hsail_count|]. split; [exact Hsource_mode|]. split; [exact Hsail_mode|].
  split; [exact (eq_trans (eq_sym (R_mc_mepc _ _ Hcsr)) Hepc)|]. split; [exact Hepc|].
  split; [exact (eq_trans (eq_sym (R_mc_mcause _ _ Hcsr)) Hcause)|]. split; [exact Hcause|].
  exact (conj (eq_trans (eq_sym (R_mc_mtval _ _ Hcsr)) Hval) Hval).
Qed.
End TorRegisterReplayTrap.

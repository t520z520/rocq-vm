(** Concrete generated EBREAK suffix after the cold-reset mixed compute
    prefix.  The suffix step number is the prefix length. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart CSR FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetEbreakTypedSuffix.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardEbreakTypedRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetEbreakMatchedFetchProvider.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerBranchComputePureLean.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeRoundInterface.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeClosed.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeFoldStatus.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardMixedIntegerRamSchedule.
From RocqVMProofs.SailEquiv Require Import Sv39EquivPmpScan.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeScheduleAppend.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSailSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSailRelaxed.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
Import ListNotations.
Open Scope Z_scope.

Local Notation reset_sys := (scalar_board_reset_sys 0x80000000).
Local Notation reset_sail_state :=
  (scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000)).
Local Definition reset_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ComputeEbreak.
Context `{FO : FloatOps}.
Context (ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_reset_compute_then_ebreak_schedule
    (steps : list reset_branch_compute_step)
    (Hround : forall sys h s n x,
      reset_branch_compute_family_round_at ram disk sectors sys h s n x)
    (Hcert : reset_branch_compute_encoding_certificate
      ram scalar_board_reset_hart steps)
    (Hhead : forall h,
      h = fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart ->
      scalar_exact_board_reset_ebreak_fetch_head (sys_ram
        (reset_sys ram disk sectors)) (csr_pmp (hart_csr h)) (hart_pc h)) :
  exists prefix_inputs prefix_boundaries prefix_observations sysmid hmid smid
      final txns tlb ic trace sysf hf,
    scalar_exact_board_ram_outcome_schedule ram disk sectors
      (reset_sys ram disk sectors) scalar_board_reset_hart reset_sail_state
      prefix_inputs prefix_boundaries prefix_observations sysmid hmid /\
    length prefix_observations = length steps /\
    scalar_exact_board_ram_outcome_schedule ram disk sectors
      sysmid hmid smid
      [ScalarAccessExactBoardEbreakTypedRound.ebreak_input sysmid
        (Z.of_nat (length steps))]
      [(false, final, reset_memory sysf, trace)]
      [mkHartMacroObservation (HTrap false 3 (hart_pc hmid)) txns] sysf hf /\
    hf = apply_trap (set_icache (set_tlb hmid tlb) ic)
      false 3 (hart_pc hmid) /\
    hmid = fold_left (reset_branch_compute_next_hart ram) steps
      scalar_board_reset_hart /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf final /\
    scalar_exact_board_ram_outcome_schedule ram disk sectors
      (reset_sys ram disk sectors) scalar_board_reset_hart reset_sail_state
      (prefix_inputs ++
        [ScalarAccessExactBoardEbreakTypedRound.ebreak_input sysmid
          (Z.of_nat (length steps))])
      (prefix_boundaries ++ [(false, final, reset_memory sysf, trace)])
      (prefix_observations ++
        [mkHartMacroObservation (HTrap false 3 (hart_pc hmid)) txns]) sysf hf /\
    sail_macro_schedule (sail_scalar_physical_effects
      (sail_rva20s64_board_config 0x80000000))
      (fun _ _ _ => True) reset_sail_state
      (reset_memory (reset_sys ram disk sectors))
      (prefix_inputs ++
        [ScalarAccessExactBoardEbreakTypedRound.ebreak_input sysmid
          (Z.of_nat (length steps))])
      (prefix_boundaries ++ [(false, final, reset_memory sysf, trace)])
      (scalar_ram_outcome_last_state reset_sail_state
        (prefix_boundaries ++ [(false, final, reset_memory sysf, trace)]))
      (reset_memory sysf) /\
    (forall admissible sail_boundaries sailf memf,
      sail_macro_schedule (sail_scalar_physical_effects
        (sail_rva20s64_board_config 0x80000000))
        admissible reset_sail_state
        (reset_memory (reset_sys ram disk sectors))
        (prefix_inputs ++
          [ScalarAccessExactBoardEbreakTypedRound.ebreak_input sysmid
            (Z.of_nat (length steps))]) sail_boundaries sailf memf ->
      sail_boundaries = prefix_boundaries ++
          [(false, final, reset_memory sysf, trace)] /\
      sailf = scalar_ram_outcome_last_state reset_sail_state
        (prefix_boundaries ++ [(false, final, reset_memory sysf, trace)]) /\
      memf = reset_memory sysf /\
      scalar_exact_board_ram_relaxed_trace_schedule
        (reset_sys ram disk sectors) scalar_board_reset_hart
        (map (fun observation =>
          (observation, board_mmio_trace
            (sail_rva20s64_board_config 0x80000000)
            (macro_bus_trace observation)))
          (prefix_observations ++
            [mkHartMacroObservation (HTrap false 3 (hart_pc hmid)) txns]))
        sysf hf).
Proof.
  intros.
  destruct (scalar_exact_board_reset_branch_compute_closed
      ram disk sectors steps Hround Hcert)
    as (prefix_inputs & prefix_boundaries & prefix_observations
      & sysmid & hmid & smid & Hprefix & Hlength & Hlast
      & Hinv & Hmemory & Hfinalhart).
  assert (Hready0 : reset_branch_compute_ready scalar_board_reset_hart).
  { unfold reset_branch_compute_ready.
    refine (conj eq_refl (conj eq_refl (conj eq_refl _))).
    apply sv39_pmp_addresses_legal_init. }
  assert (Hready : reset_branch_compute_ready hmid).
  { rewrite Hfinalhart.
    exact (reset_branch_compute_fold_ready ram steps scalar_board_reset_hart
      Hready0). }
  assert (Hram : sys_ram sysmid = ram).
  { pose proof (f_equal sail_main_ram Hmemory) as Hram.
    change (sys_ram sysmid = ram) in Hram. exact Hram. }
  assert (Hhead_mid : scalar_exact_board_reset_ebreak_fetch_head
      (sys_ram sysmid) (csr_pmp (hart_csr hmid)) (hart_pc hmid)).
  { rewrite Hram, Hfinalhart. apply Hhead. reflexivity. }
  assert (Hready_mid : mixed_integer_source_ready hmid).
  { change (reset_branch_compute_ready hmid). exact Hready. }
  destruct (scalar_exact_board_reset_ebreak_typed_suffix
      ram disk sectors sysmid hmid smid (Z.of_nat (length steps))
      Hinv Hready_mid Hhead_mid)
    as (sysf & hf & final & trace & txns & tlb & ic & Hhf & Htail).
  set (tail_input := ScalarAccessExactBoardEbreakTypedRound.ebreak_input
    sysmid (Z.of_nat (length steps))).
  set (tail_boundary := (false, final, reset_memory sysf, trace)).
  set (tail_observation := mkHartMacroObservation
    (HTrap false 3 (hart_pc hmid)) txns).
  set (inputs := prefix_inputs ++ [tail_input]).
  set (boundaries := prefix_boundaries ++ [tail_boundary]).
  set (observations := prefix_observations ++ [tail_observation]).
  assert (Hcombined : scalar_exact_board_ram_outcome_schedule ram disk sectors
      (reset_sys ram disk sectors) scalar_board_reset_hart reset_sail_state
      inputs boundaries observations sysf hf).
  { unfold inputs, boundaries, observations, tail_input, tail_boundary,
      tail_observation.
    eapply scalar_exact_board_ram_outcome_schedule_append; [exact Hprefix|].
    rewrite Hlast. exact Htail. }
  assert (Hsail : sail_macro_schedule
      (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
      (fun _ _ _ => True) reset_sail_state
      (reset_memory (reset_sys ram disk sectors)) inputs boundaries
      (scalar_ram_outcome_last_state reset_sail_state boundaries)
      (reset_memory sysf)).
  { exact (scalar_exact_board_ram_outcome_schedule_has_sail_schedule
      ram disk sectors (reset_sys ram disk sectors) scalar_board_reset_hart
      reset_sail_state inputs boundaries observations sysf hf Hcombined). }
  assert (Hfinal_boundary :
      scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf final).
  { inversion Htail as
      [|sys0 h0 s0 i0 waiting0 sys1 h1 s1 trace0 observation0
        inputs0 boundaries0 observations0 sysf0 hf0 Hrun Htailround Htail']; subst.
    inversion Htail'; subst.
    eapply ram_outcome_boundary; exact Htailround. }
  exists prefix_inputs, prefix_boundaries, prefix_observations, sysmid, hmid,
    smid, final, txns, tlb, ic, trace, sysf, hf.
  unfold tail_input, tail_boundary, tail_observation, inputs, boundaries,
    observations in *.
  split; [exact Hprefix|].
  split; [exact Hlength|].
  split.
  - change (scalar_exact_board_ram_outcome_schedule ram disk sectors
      sysmid hmid smid [tail_input] [tail_boundary] [tail_observation] sysf hf).
    unfold tail_input, tail_boundary, tail_observation. exact Htail.
  - split; [exact Hhf|].
    split; [exact Hfinalhart|].
    split; [exact Hfinal_boundary|].
    split.
    + change (scalar_exact_board_ram_outcome_schedule ram disk sectors
        (reset_sys ram disk sectors) scalar_board_reset_hart reset_sail_state
        inputs boundaries observations sysf hf).
      exact Hcombined.
    + split.
      * change (sail_macro_schedule
          (sail_scalar_physical_effects
            (sail_rva20s64_board_config 0x80000000))
          (fun _ _ _ => True) reset_sail_state
          (reset_memory (reset_sys ram disk sectors)) inputs boundaries
          (scalar_ram_outcome_last_state reset_sail_state boundaries)
          (reset_memory sysf)).
        exact Hsail.
      * intros admissible sail_boundaries sailf memf Hsail'.
        exact (scalar_exact_board_certified_sail_schedule_has_relaxed_trace
          ram disk sectors (reset_sys ram disk sectors)
          scalar_board_reset_hart reset_sail_state inputs boundaries
          observations sysf hf admissible sail_boundaries sailf memf
          Hcombined Hsail').
Qed.

End ComputeEbreak.

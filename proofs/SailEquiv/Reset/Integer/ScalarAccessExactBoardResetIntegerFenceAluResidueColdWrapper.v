(** Cold-reset wrapper for the residue-aware provider-independent domain
    certificate.  The caller supplies one unified FENCE.I round provider for
    either residue; all other families use their checked providers. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import Sv39EquivPmpScan.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeScheduleAppend.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSailSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSailRelaxed.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardMixedIntegerRamSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerFenceAluResidueLinear.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerFenceAluResidueDomainCertificate.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardMixedLinearProviders.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardMixedUpperRoundAdapter.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareBaseAluLinearRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareBaseAluResidueTwoLinearRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardLinearRamSchedule.

Open Scope Z_scope.

Local Notation residue_reset_board := (sail_rva20s64_board_config 0x80000000).
Local Notation residue_reset_sys := (scalar_board_reset_sys 0x80000000).
Local Notation residue_reset_sail_state :=
  (scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000)).

Section ResetResidueSchedule.
Context `{FO : FloatOps}.
Context (ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_reset_integer_fence_alu_residue_sail_relaxed
    (steps : list reset_integer_fence_alu_residue_step)
    (Hfence : residue_fence_round_provider ram disk sectors) :
  reset_integer_fence_alu_residue_encoding_certificate ram
      (hart_pc scalar_board_reset_hart) steps ->
  bv_unsigned (hart_pc scalar_board_reset_hart) +
    reset_integer_fence_alu_residue_byte_length steps <= 0x100000000 ->
  exists inputs boundaries observations sysf hf sf,
    scalar_exact_board_ram_outcome_schedule ram disk sectors
      (residue_reset_sys ram disk sectors) scalar_board_reset_hart residue_reset_sail_state
      inputs boundaries observations sysf hf /\
    length observations = length steps /\
    scalar_ram_outcome_last_state residue_reset_sail_state boundaries = sf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf) =
      mkSailPhysicalMemory
        (sys_rom (residue_reset_sys ram disk sectors))
        (sys_ram (residue_reset_sys ram disk sectors)) /\
    sail_macro_schedule (sail_scalar_physical_effects residue_reset_board)
      (fun _ _ _ => True) residue_reset_sail_state
      (mkSailPhysicalMemory (sys_rom (residue_reset_sys ram disk sectors))
        (sys_ram (residue_reset_sys ram disk sectors)))
      inputs boundaries sf (mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf)) /\
    (forall admissible sail_boundaries sailf memf,
      sail_macro_schedule (sail_scalar_physical_effects residue_reset_board) admissible
        residue_reset_sail_state
        (mkSailPhysicalMemory (sys_rom (residue_reset_sys ram disk sectors))
          (sys_ram (residue_reset_sys ram disk sectors)))
        inputs sail_boundaries sailf memf ->
      sail_boundaries = boundaries /\ sailf = sf /\
      memf = mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf) /\
      scalar_exact_board_ram_relaxed_trace_schedule
        (residue_reset_sys ram disk sectors) scalar_board_reset_hart
        (map (fun observation =>
          (observation, board_mmio_trace residue_reset_board
            (macro_bus_trace observation))) observations)
        sysf hf).
Proof.
  intros Hencoded Hbound.
  pose proof (scalar_exact_board_mixed_rvc_linear_provider_proof ram disk sectors) as Hrvc.
  pose proof (scalar_exact_board_mixed_upper_round_provider ram disk sectors) as Hupper.
  pose proof (scalar_exact_board_bare_base_alu_linear_provider ram disk sectors) as Hbase0'.
  pose proof (scalar_exact_board_bare_residue_two_base_alu_linear_provider ram disk sectors) as Hbase2'.
  set (sys := residue_reset_sys ram disk sectors).
  set (h := scalar_board_reset_hart).
  set (s := residue_reset_sail_state).
  assert (Hinv : scalar_exact_board_fetch_fault_invariant ram disk sectors sys h s).
  { split; [apply rt_refl|]. split; [apply icache_byte_matches_ram_empty|].
    apply scalar_exact_board_boundary_from_reset. lia. }
  assert (Hready : reset_integer_fence_alu_residue_ready h).
  { unfold reset_integer_fence_alu_residue_ready, mixed_integer_source_ready, h.
    refine (conj eq_refl (conj eq_refl (conj eq_refl _))).
    apply sv39_pmp_addresses_legal_init. }
  assert (Hround : @linear_round_provider FO ram disk sectors
      reset_integer_fence_alu_residue_step reset_integer_fence_alu_residue_advance
      reset_integer_fence_alu_residue_ready reset_integer_fence_alu_residue_head
      ScalarAccessExactBoardResetIntegerFenceAluResidueLinear.residue_family_input).
  { apply scalar_exact_board_reset_integer_fence_alu_residue_linear_provider.
    - exact Hrvc.
    - exact Hupper.
    - exact Hbase0'.
    - exact Hbase2'.
    - exact Hfence. }
  assert (Hcert : @linear_ram_certificate reset_integer_fence_alu_residue_step
      reset_integer_fence_alu_residue_advance reset_integer_fence_alu_residue_head
      ram (csr_pmp (hart_csr h)) (hart_pc h) steps).
  { eapply scalar_exact_board_reset_integer_fence_alu_residue_certificate_from_global_bound.
    - exact Hencoded.
    - unfold h. reflexivity.
    - exact Hbound.
    - left. unfold h. reflexivity. }
  destruct (@linear_ram_schedule FO ram disk sectors
      reset_integer_fence_alu_residue_step reset_integer_fence_alu_residue_advance
      reset_integer_fence_alu_residue_ready reset_integer_fence_alu_residue_head
      ScalarAccessExactBoardResetIntegerFenceAluResidueLinear.residue_family_input
      Hround sys h s 0 steps Hinv Hready Hcert)
    as (inputs & boundaries & observations & sysf & hf & sf & Htyped
      & Hlength & Hlast & Hfinal & Hmemory).
  subst sf.
  exists inputs, boundaries, observations, sysf, hf,
    (scalar_ram_outcome_last_state residue_reset_sail_state boundaries).
  split; [exact Htyped|]. split; [exact Hlength|]. split; [reflexivity|].
  split; [exact Hfinal|]. split; [exact Hmemory|]. split.
  - exact (scalar_exact_board_ram_outcome_schedule_has_sail_schedule
      ram disk sectors sys h s inputs boundaries observations sysf hf Htyped).
  - intros admissible sail_boundaries sailf memf Hsail.
    destruct (scalar_exact_board_certified_sail_schedule_has_relaxed_trace
      ram disk sectors sys h s inputs boundaries observations sysf hf
      admissible sail_boundaries sailf memf Htyped Hsail)
      as (Hb & Hs & Hm & Hrel).
    exact (conj Hb (conj Hs (conj Hm Hrel))).
Qed.
End ResetResidueSchedule.


(** Cold-reset FENCE.I/ALU/RVC family schedule, packaged as a generated Sail
    schedule and the existing certified relaxed-trace bridge. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode FloatOps Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  BareFetch ICacheBoundary Sv39EquivPmpScan MacroSchedule SailPhysicalBus SailScalarPhysicalBus BoardMmioTrace SeqMacroOutcome.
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
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerFenceAluCertificateFromGlobalBound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerFenceAluLinear.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardMixedLinearProviders.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardMixedUpperRoundAdapter.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareBaseAluLinearRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardLinearRamSchedule.

Open Scope Z_scope.

Local Notation reset_board := (sail_rva20s64_board_config 0x80000000).
Local Notation reset_sys := (scalar_board_reset_sys 0x80000000).
Local Notation reset_sail_state :=
  (scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000)).
Local Definition reset_fence_head (ram : RamState) (pmp : PmpState)
    (pc : paddr) (raw : word32) : Prop :=
  raw = ram_word32 ram pc /\
  decode32 raw = Some I_FenceI /\
  Z.rem (bv_unsigned pc) 4 = 0 /\
  range_contains 0x80000000 0x80000000 pc W4 = true /\
  pmp_check pmp PrivM pc W4 AccFetch = true.

Section ResetSchedule.
Context `{FO : FloatOps}.
Context (ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_reset_integer_fence_alu_sail_relaxed
    (Hfence : reset_integer_fence_round_provider ram disk sectors reset_fence_head)
    (steps : list reset_integer_fence_alu_step) :
  reset_integer_fence_alu_encoding_certificate ram
      (hart_pc scalar_board_reset_hart) steps ->
  bv_unsigned (hart_pc scalar_board_reset_hart) +
    reset_integer_fence_alu_byte_length steps <= 0x100000000 ->
  exists inputs boundaries observations sysf hf sf,
    scalar_exact_board_ram_outcome_schedule ram disk sectors
      (reset_sys ram disk sectors) scalar_board_reset_hart reset_sail_state
      inputs boundaries observations sysf hf /\
    length observations = length steps /\
    scalar_ram_outcome_last_state reset_sail_state boundaries = sf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf) =
      mkSailPhysicalMemory
        (sys_rom (reset_sys ram disk sectors))
        (sys_ram (reset_sys ram disk sectors)) /\
    sail_macro_schedule (sail_scalar_physical_effects reset_board)
      (fun _ _ _ => True) reset_sail_state
      (mkSailPhysicalMemory (sys_rom (reset_sys ram disk sectors))
        (sys_ram (reset_sys ram disk sectors)))
      inputs boundaries sf (mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf)) /\
    (forall admissible sail_boundaries sailf memf,
      sail_macro_schedule (sail_scalar_physical_effects reset_board) admissible
        reset_sail_state
        (mkSailPhysicalMemory (sys_rom (reset_sys ram disk sectors))
          (sys_ram (reset_sys ram disk sectors)))
        inputs sail_boundaries sailf memf ->
      sail_boundaries = boundaries /\
      sailf = sf /\
      memf = mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf) /\
      scalar_exact_board_ram_relaxed_trace_schedule
        (reset_sys ram disk sectors) scalar_board_reset_hart
        (map (fun observation =>
          (observation, board_mmio_trace reset_board
            (macro_bus_trace observation))) observations)
        sysf hf).
Proof.
  intros Hencoded Hbound.
  pose proof (scalar_exact_board_mixed_rvc_linear_provider_proof ram disk sectors) as Hrvc.
  pose proof (scalar_exact_board_mixed_upper_round_provider ram disk sectors) as Hupper.
  pose proof (scalar_exact_board_bare_base_alu_linear_provider ram disk sectors) as Hbase.
  set (sys := reset_sys ram disk sectors).
  set (h := scalar_board_reset_hart).
  set (s := reset_sail_state).
  set (fence_head := reset_fence_head).
  assert (Hinv : scalar_exact_board_fetch_fault_invariant ram disk sectors sys h s).
  { split; [apply rt_refl|].
    split; [apply icache_byte_matches_ram_empty|].
    apply scalar_exact_board_boundary_from_reset. lia. }
  assert (Hready : mixed_integer_source_ready h).
  { unfold mixed_integer_source_ready, h.
    refine (conj eq_refl (conj eq_refl (conj eq_refl _))).
    apply sv39_pmp_addresses_legal_init. }
  assert (Hfence_convert : forall source_ram pc raw,
      raw = ram_word32 source_ram pc ->
      decode32 raw = Some I_FenceI ->
      Z.rem (bv_unsigned pc) 4 = 0 ->
      range_contains 0x80000000 0x80000000 pc W4 = true ->
      pmp_check (csr_pmp (hart_csr scalar_board_reset_hart))
        PrivM pc W4 AccFetch = true ->
      fence_head source_ram (csr_pmp (hart_csr scalar_board_reset_hart)) pc raw).
  { intros source_ram pc raw Hraw Hdecode Hrem Hrange Hpmp.
    exact (conj Hraw (conj Hdecode (conj Hrem (conj Hrange Hpmp)))). }
  assert (Hround : @linear_round_provider FO ram disk sectors
      reset_integer_fence_alu_step reset_integer_fence_alu_advance
      reset_integer_fence_alu_ready
      (reset_integer_fence_alu_head fence_head)
      ScalarAccessExactBoardResetIntegerFenceAluLinear.family_input).
  { apply scalar_exact_board_reset_integer_fence_alu_linear_provider.
    - exact Hrvc.
    - exact Hupper.
    - exact Hbase.
    - exact Hfence. }
  assert (Hcert : @linear_ram_certificate reset_integer_fence_alu_step
      reset_integer_fence_alu_advance (reset_integer_fence_alu_head fence_head)
      ram (csr_pmp (hart_csr h)) (hart_pc h) steps).
  { eapply scalar_exact_board_reset_integer_fence_alu_certificate_from_global_bound.
    - exact Hfence_convert.
    - exact Hencoded.
    - unfold h. reflexivity.
    - exact Hbound.
    - left. unfold h. reflexivity. }
  destruct (@linear_ram_schedule FO ram disk sectors
      reset_integer_fence_alu_step reset_integer_fence_alu_advance
      reset_integer_fence_alu_ready (reset_integer_fence_alu_head fence_head)
      ScalarAccessExactBoardResetIntegerFenceAluLinear.family_input
      Hround sys h s 0 steps Hinv Hready Hcert)
    as (inputs & boundaries & observations & sysf & hf & sf & Htyped
      & Hlength & Hlast & Hfinal & Hmemory).
  subst sf.
  exists inputs, boundaries, observations, sysf, hf,
    (scalar_ram_outcome_last_state reset_sail_state boundaries).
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
End ResetSchedule.

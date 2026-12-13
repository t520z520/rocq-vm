(** Cold-reset assembly of the mixed integer schedule.  The aligned upper
    round remains an explicit provider; compressed rounds and the global
    RAM/PMP certificate are supplied by checked reset providers. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailPhysicalBus ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamOutcomeScheduleAppend
  Sv39EquivPmpScan ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaBoundary ICacheBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessExactBoardMixedIntegerRamSchedule
  ScalarAccessExactBoardMixedIntegerRamCertificateFromGlobalBound.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_mixed_integer_ram_schedule
    `{FloatOps} ram disk sectors steps
    (Hupper : mixed_upper_round_provider ram disk sectors) :
  mixed_integer_source_encoding_certificate ram
    (hart_pc scalar_board_reset_hart) steps ->
  bv_unsigned (hart_pc scalar_board_reset_hart) +
    mixed_integer_byte_length steps <= 0x100000000 ->
  exists inputs boundaries observations sysf hf sf,
    scalar_exact_board_ram_outcome_schedule ram disk sectors
      (scalar_board_reset_sys 0x80000000 ram disk sectors)
      scalar_board_reset_hart
      (scalar_configure_exact_board_pma 0x80000000
        (scalar_board_reset_sail_state 0x80000000))
      inputs boundaries observations sysf hf /\
    length observations = length steps /\
    scalar_ram_outcome_last_state
      (scalar_configure_exact_board_pma 0x80000000
        (scalar_board_reset_sail_state 0x80000000)) boundaries = sf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf) =
      mkSailPhysicalMemory
        (sys_rom (scalar_board_reset_sys 0x80000000 ram disk sectors))
        (sys_ram (scalar_board_reset_sys 0x80000000 ram disk sectors)).
Proof.
  intros Hencoded Hbound.
  set (sys := scalar_board_reset_sys 0x80000000 ram disk sectors).
  set (h := scalar_board_reset_hart).
  set (s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000)).
  assert (Hinv : scalar_exact_board_fetch_fault_invariant ram disk sectors sys h s).
  { split; [apply rt_refl|].
    split; [apply icache_byte_matches_ram_empty|].
    apply scalar_exact_board_boundary_from_reset. lia. }
  assert (Hready : mixed_integer_source_ready h).
  { unfold mixed_integer_source_ready, h.
    refine (conj eq_refl (conj eq_refl (conj eq_refl _))).
    apply sv39_pmp_addresses_legal_init. }
  assert (Hcert : mixed_integer_ram_certificate ram
      (csr_pmp (hart_csr h)) (hart_pc h) steps).
  { unfold h.
    change (mixed_integer_source_encoding_certificate ram
      (Z_to_bv 64 0x80000000) steps) in Hencoded.
    change (bv_unsigned (Z_to_bv 64 0x80000000) +
      mixed_integer_byte_length steps <= 0x100000000) in Hbound.
    pose proof (scalar_exact_board_mixed_integer_ram_certificate_from_global_bound
      ram steps Hencoded Hbound) as Hcertificate.
    change (mixed_integer_ram_certificate ram
      (csr_pmp (hart_csr scalar_board_reset_hart))
      (Z_to_bv 64 0x80000000) steps).
    exact Hcertificate. }
  destruct (scalar_exact_board_mixed_integer_ram_schedule
      ram disk sectors ram steps Hupper sys h s 0 eq_refl Hinv Hready Hcert)
    as (inputs & boundaries & observations & sysf & hf & sf
      & Hschedule & Hobservation_length & Hlast & Hinvf & Hmemory).
  exists inputs, boundaries, observations, sysf, hf, sf.
  change (scalar_exact_board_ram_outcome_schedule ram disk sectors sys h s
      inputs boundaries observations sysf hf /\
    length observations = length steps /\
    scalar_ram_outcome_last_state s boundaries = sf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf) =
      mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)).
  exact (conj Hschedule
    (conj Hobservation_length (conj Hlast (conj Hinvf Hmemory)))).
Qed.

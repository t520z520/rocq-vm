(** Execute a certified compressed ALU program directly from exact reset. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailPhysicalBus ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRamOutcomeScheduleAppend
  ScalarAccessExactBoardBareRvcRamSchedule ScalarAccessExactBoardBareRvcRamProgram
  ICacheBoundary Sv39EquivPmpScan.

Open Scope Z_scope.

Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_reset_rvc_program_schedule
    `{FloatOps} ram disk sectors code :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  scalar_bare_rvc_ram_program ram (csr_pmp (hart_csr h)) (hart_pc h) code ->
  exists inputs boundaries observations sysf hf sf,
    scalar_exact_board_ram_outcome_schedule ram disk sectors sys h s
      inputs boundaries observations sysf hf /\
    length observations = length code /\
    scalar_ram_outcome_last_state s boundaries = sf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    memory sysf = memory sys.
Proof.
  intros sys h s Hcode.
  assert (Hinv : scalar_exact_board_fetch_fault_invariant ram disk sectors sys h s).
  { split; [apply rt_refl|].
    split; [apply icache_byte_matches_ram_empty|].
    apply scalar_exact_board_boundary_from_reset. lia. }
  destruct (scalar_bare_rvc_ram_program_path ram code h eq_refl eq_refl eq_refl
    (sv39_pmp_addresses_legal_init) Hcode) as (observations & hf & Hpath & Hlength).
  destruct (scalar_exact_board_bare_rvc_ram_schedule ram disk sectors ram h observations hf
    Hpath sys s 0 eq_refl Hinv)
    as (inputs & boundaries & sysf & sf & Hschedule & _ & Hlast & Hinvf & Hmem).
  exists inputs, boundaries, observations, sysf, hf, sf.
  exact (conj Hschedule (conj Hlength (conj Hlast (conj Hinvf Hmem)))).
Qed.

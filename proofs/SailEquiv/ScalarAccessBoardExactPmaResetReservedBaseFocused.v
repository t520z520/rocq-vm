(** * Actual cold-reset trap for the reserved base instruction 0x6b. *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailMacro SailMacroOutcome SailPhysicalBus SailScalarPhysicalBus SailBoardInputs
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma BareFetch
  ScalarAccessExactBoardReservedBaseActiveSlot16Focused
  ScalarAccessExactBoardResetIllegalPairedFocused
  ScalarAccessPmpSlot16CertifiedSchedule BoundaryOutcomeAgreement.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_reserved_base_focused ram disk sectors :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let i := sail_board_macro_input 0x80000000 sys 0 false in
  ram_word32 ram (hart_pc h) = scalar_reserved_base_word_focused ->
  scalar_pmp_slot16_round_safe 0x80000000 i s mem /\
  exists final trace,
    let effects := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000) in
    sail_macro_step effects 0 false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome effects 0 false s mem false trace
      (HTrap false (exception_code ExcIllegalInstr)
        (zext64 scalar_reserved_base_word_focused)).
Proof.
  intros sys h s mem i Hword.
  eapply scalar_exact_board_reset_illegal_focused.
  - exact Hword.
  - apply bv_eq. reflexivity.
  - exact scalar_reserved_base_sail_decode_focused.
Qed.

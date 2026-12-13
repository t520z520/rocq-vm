(** * Paired cold-reset trap for reserved instruction 0x6b *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessExactBoardResetIllegalPairedFocused ScalarAccessExactBoardReservedBaseActiveSlot16Focused
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma BareFetch
  SailMacro SailMacroOutcome SailPhysicalBus SailScalarPhysicalBus SailBoardInputs
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace BoundaryOutcomeAgreement.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_reserved_base_paired_focused `{FloatOps} ram disk sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let i := sail_board_macro_input 0x80000000 sys 0 false in
  let txns := fetch32_txns ram (hart_pc h) in
  let code := exception_code ExcIllegalInstr in
  let tval := zext64 scalar_reserved_base_word_focused in
  ram_word32 ram (hart_pc h) = scalar_reserved_base_word_focused ->
  scalar_pmp_slot16_round_safe 0x80000000 i s mem /\
  exists filled final trace,
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) h
      (HTrap false code tval, HBus txns)
      (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled) false code tval) /\
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      0 false s mem false trace (HTrap false code tval) /\
    Forall scalar_pmp_slot16_event_safe trace /\
    scalar_pmp_slot16_not_tor_locked final.
Proof.
  intros board sys h s mem i txns code tval Hword.
  eapply scalar_exact_board_reset_illegal_paired_focused.
  - exact Hword.
  - apply bv_eq. reflexivity.
  - reflexivity.
  - exact scalar_reserved_base_sail_decode_focused.
Qed.

(** The actual cold-reset macro outcome is unique for any other run and label. *)
Corollary scalar_exact_board_reset_reserved_base_paired_focused_outcome_unique
    `{FloatOps} ram disk sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  ram_word32 ram (hart_pc scalar_board_reset_hart) = scalar_reserved_base_word_focused ->
  forall waiting' final' mem' trace' outcome',
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem waiting' final' mem' trace' ->
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      0 false s mem waiting' trace' outcome' ->
    outcome' = HTrap false (exception_code ExcIllegalInstr)
      (zext64 scalar_reserved_base_word_focused).
Proof.
  intros board sys s mem Hword.
  eapply scalar_exact_board_reset_illegal_paired_focused_outcome_unique.
  - exact Hword.
  - apply bv_eq. reflexivity.
  - reflexivity.
  - exact scalar_reserved_base_sail_decode_focused.
Qed.

(** * Add base decode rejection and undefined CSR traps to register-sampled replay *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaObservedBaseIllegal ScalarAccessBoardExactPmaReservedBaseReplay
  ScalarAccessBoardExactPmaObservedUndefinedCustomCsr
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessExactBoardRegisterReplayBeforeInstruction.

Definition scalar_exact_board_register_illegal_instruction_input i s mem :=
  scalar_exact_board_observed_base_illegal_input i s mem \/
  scalar_exact_board_reserved_base_fetch_input i s mem \/
  scalar_exact_board_observed_illegal_custom_m_csr_input i s mem.

Theorem scalar_exact_board_register_board_illegal_instruction_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_register_board_before_instruction_admissible initial_ram disk sectors
      scalar_exact_board_register_illegal_instruction_input).
Proof.
  apply scalar_exact_board_register_board_before_instruction_matcher.
  intros i sys h s waiting final mem trace Hboundary Hpmm [Hbase|[Hreserved|Hcsr]] Hrun.
  - exact (scalar_exact_board_observed_base_illegal_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final mem trace Hboundary Hpmm Hbase Hrun).
  - exact (scalar_exact_board_reserved_base_fetch_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final mem trace Hboundary Hpmm Hreserved Hrun).
  - exact (scalar_exact_board_observed_illegal_custom_m_csr_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final mem trace Hboundary Hpmm Hcsr Hrun).
Qed.

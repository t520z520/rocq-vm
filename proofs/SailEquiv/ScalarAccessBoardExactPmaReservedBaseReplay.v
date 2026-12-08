(** * Replay the reserved encoding on the register-sampled board *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement ClockBridge HartStateEquiv IrqEquivUpdateFull MacroSchedule SeqMacroOutcome
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaReservedBaseOpcode
  ScalarAccessBoardExactPmaReservedBaseFromFetch ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessExactBoardRegisterReplayBeforeInstruction.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_reserved_base_fetch_input i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  exists fetched trace, sail_run handle (Sail.fetch tt) (sampled, mem)
    (ST.F_Base scalar_reserved_base_word) (fetched, mem) trace.

Theorem scalar_exact_board_reserved_base_fetch_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_reserved_base_fetch_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ (Hexit & Htick & Hactive & Hdispatch & Hfetch) Hrun.
  pose proof Hinvariant as (_ & _ & Hboundary).
  assert (Hwait : hart_wait h = false).
  { exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive). }
  destruct (scalar_exact_board_reserved_base_from_fetch initial_ram disk sectors i sys h s
    Hinvariant Hwait Hdispatch Hfetch)
    as (sys' & h' & final' & trace' & txns & Hexpected & Hsource & Hlabel & Hclock & Hnext & Hcontrols & _).
  rewrite Hexit, Htick in Hrun.
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hexpected)
    as (-> & -> & -> & ->).
  exists sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcIllegalInstr)
    (zext64 scalar_reserved_base_word)) txns).
  split; [reflexivity|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) false trace' (HTrap false (exception_code ExcIllegalInstr)
        (zext64 scalar_reserved_base_word))). now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.

Corollary scalar_exact_board_register_board_reserved_base_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_register_board_before_instruction_admissible initial_ram disk sectors
      scalar_exact_board_reserved_base_fetch_input).
Proof.
  apply scalar_exact_board_register_board_before_instruction_matcher.
  apply scalar_exact_board_reserved_base_fetch_ram_outcome_matcher.
Qed.

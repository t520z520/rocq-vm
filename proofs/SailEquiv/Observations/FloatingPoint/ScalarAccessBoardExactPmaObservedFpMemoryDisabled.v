(** * Exact-board replay of FLW, FLD, FSW and FSD with FS off *)
From Stdlib Require Import Bool ZArith.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv
  MachineRegisterEquiv PCBridge MacroSchedule SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessFpLoadExecution ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaObservedIllegalDecodeOrFpDisabled
  ScalarAccessRawFpMemoryEncoding ScalarAccessFpDisabledGuard ScalarAccessFpMemoryDisabledDecode.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_exact_board_observed_fp_memory_disabled_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0 /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fmt,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Illegal_Instruction tt, info))) /\
      ST.instr_info_compressed info = false /\
      (bv_extract 0 7 (ST.instr_info_instbits info) = Z_to_bv 7 0x07 \/
       bv_extract 0 7 (ST.instr_info_instbits info) = Z_to_bv 7 0x27) /\
      bv_extract 12 3 (ST.instr_info_instbits info) = scalar_fp_mem_funct3 fmt.

Theorem scalar_exact_board_observed_fp_memory_disabled_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_fp_memory_disabled_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm
    (Hexit & Htick & Hfs & Hadmit) Hrun.
  eapply scalar_exact_board_observed_illegal_decode_or_fp_disabled_ram_outcome_matcher;
    [exact Hinvariant|exact Hpmm| |exact Hrun].
  split; [exact Hexit|]. split; [exact Htick|]. split.
  - intros source Hrel. unfold fp_enabled, mstatus_fs.
    apply negb_false_iff, bool_decide_eq_true_2.
    rewrite <- (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)).
    exact Hfs.
  - intros waiting' final' mem' trace' Hrun'.
    destruct (Hadmit waiting' final' mem' trace' Hrun')
      as (info & fmt & Htyped & Hcompressed & Hopcode & Hwidth).
    exists info. split; [exact Htyped|]. split; [exact Hcompressed|].
    intros word <-. split.
    + right. destruct Hopcode as [Hload | Hstore].
      * eexists. split; [exact (scalar_decode_raw_fp_load _ _ Hload Hwidth)|reflexivity].
      * eexists. split; [exact (scalar_decode_raw_fp_store _ _ Hstore Hwidth)|reflexivity].
    + intros fetched source Hrel Hmisa Hsourcefs.
      destruct (scalar_sail_fp_memory_width_disabled_before_nextpc
        reject_effects source fetched _ (scalar_fp_mem_width fmt) Hrel Hsourcefs
        ltac:(destruct fmt; [left|right]; reflexivity)) as (width_trace & Hguard).
      destruct Hopcode as [Hload | Hstore].
      * eapply scalar_sail_decode_fp_load_disabled_from_width_guard; eassumption.
      * eapply scalar_sail_decode_fp_store_disabled_from_width_guard; eassumption.
Qed.

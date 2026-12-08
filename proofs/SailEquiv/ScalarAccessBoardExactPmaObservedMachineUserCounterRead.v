(** * Exact observed machine reads of the unprivileged counter aliases *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap list decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull SailIrqUpdate ActiveOpImm ScalarAccessActiveLoad
  ScalarAccessPmaRangeComposition XRegBridge MacroSchedule ICacheBoundary SeqMacroOutcome
  BoundaryOutcomeAgreement PCBridge CsrComposition CsrExecCore
  ScalarAccessMachineTrapCsrRead ScalarAccessUserCounterRead ScalarAccessBoardExactPmaObservedUserCounterReadFetch CsrEquiv_SupervisorVecSatp
  MisaPreservation PrivEquiv_MretSret ScalarAccessCounterGates ScalarAccessCsrDecodeSymbolicComplete
  SailRunDeterminism SailMacroOutcome ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaRetiredBaseFetch ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessCsrDecodeComplete
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardControls ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaIntWrite SailBoardInputs ClintEquiv_Profile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedUserCounterRead
  ScalarAccessBoardBoundaryComposition.
From RocqVMProofs.SailEquiv Require SailPostlude ScalarAccessUpdateMip.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_machine_user_counter_read_input i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  ST.register_lookup SailPostlude.sail_priv_reg s = ST.Machine /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info target rd immediate clear,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      decode32 (ST.instr_info_instbits info) =
        Some (scalar_user_counter_read_source_insn target rd immediate clear).


Theorem scalar_exact_board_observed_machine_user_counter_read_ram_outcome_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_machine_user_counter_read_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm
    (Hexit & Htick & Hmachine & Hadmit) Hactual.
  destruct (Hadmit waiting final final_mem trace Hactual)
    as (info & target & rd & immediate & clear & Htyped & Hcompressed & Hsource_decode).
  rewrite Hexit, Htick in Hactual. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  assert (Hretired : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome.
    change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
    rewrite Hactive.
    exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))).
    exact (conj Htyped eq_refl). }
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  assert (Haccess : counter_accessible (hart_csr h) (hart_priv h) (scalar_user_counter_index target) = true).
  { pose proof (R_hart_privilege _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hpriv.
    unfold R_privilege in Hpriv. rewrite Hmachine in Hpriv.
    destruct (hart_priv h); discriminate || reflexivity. }
  set (raw := scalar_user_counter_read_word target rd immediate clear).
  assert (Hbits : ST.instr_info_instbits info = raw)
    by (apply (proj1 (scalar_user_counter_read_decode_iff _ _ _ _ _)); exact Hsource_decode).
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info raw
    Hinvariant Hactual Hretired ltac:(now rewrite Hactive) Hcompressed Hbits)
    as (Hwait & txns & tlb & ic & fetched & tf & Hmatch & Hsafe).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i) waiting
    final final_mem trace Hboundary Hwait Hactual Hretired) as Hnone.
  assert (Hdecode : decode32 raw = Some (scalar_user_counter_read_source_insn target rd immediate clear))
    by (apply (proj2 (scalar_user_counter_read_decode_iff _ _ _ _ _)); reflexivity).
  rewrite Hdecode in Hmatch.
  destruct (scalar_exact_board_user_counter_read_from_matched_fetch_with_controls sys h s (input_step_no i)
    target rd immediate clear tlb ic txns fetched tf
    Hboundary Hwait Hnone Haccess Hmatch Hsafe)
    as (paired & paired_trace & Hlabel & Hmacro & _ & Hclock & Hboundary' & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hmacro)
    as (Hwaiting & Hend & Hmem & _).
  subst paired.
  pose proof Hmatch as (Hsource & Hbus & _).
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 raw (Some (scalar_user_counter_read_source_insn target rd immediate clear)) tlb ic
    (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus)) as Hicache.
  set (h' := set_sbuf (retire_to
    (write_xreg (set_icache (set_tlb h tlb) ic) rd
      (scalar_user_counter_value target (hart_csr h) (clint_mtime (sys_clint sys))))
    (bv_add_Z (hart_pc h) 4)) []).
  exists (scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))), h',
    (mkHartMacroObservation HRetired txns).
  split; [exact Hmem|]. constructor.
  - exact Hlabel.
  - now rewrite Hexit.
  - exact Hclock.
  - split.
    + eapply rt_trans; [exact Hreach|]. apply scalar_exact_board_silent_steps_reachable.
      exact (scalar_macro_execution_schedule _ _ _ _ _ _ _ _
        (scalar_clocked_macro_execution _ _ _ _ _ _ _ _ Hclock)).
    + split; [|exact Hboundary'].
      change (icache_byte_matches_ram (sys_ram sys)
        (hart_icache (write_xreg (set_icache (set_tlb h tlb) ic) rd
          (scalar_user_counter_value target (hart_csr h) (clint_mtime (sys_clint sys)))))).
      unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache.
  - exact Hcontrols.
Qed.


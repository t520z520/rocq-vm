(** * Recover a typed base ECALL or EBREAK round from its actual trap run *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast Hart CSR Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SailRunDeterminism SeqMacroOutcome BoundaryOutcomeAgreement
  MacroSchedule ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessActiveFetchInstructionBits
  ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessSourceBoardMacro ICacheBoundary
  EcallEbreakEquiv EcallEbreakEquiv_ActiveMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaSoftwareTrap.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ObservedSoftwareTrap.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).
Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_observed_base_software_trap_word (raw : word32) : Prop :=
  raw = sync_instruction_word MachineEcall \/ raw = sync_instruction_word MachineEbreak.

Definition scalar_exact_board_observed_software_trap_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys -> boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists fault_priv context fault_pc info cause tval,
      let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
      waiting = false /\
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = false /\
      scalar_observed_base_software_trap_word (ST.instr_info_instbits info) /\
      sail_exception_outcome context = HTrap false cause tval /\
      ((ST.instr_info_instbits info = sync_instruction_word MachineEcall /\
        cause = exception_code (ecall_exception (hart_priv h)) /\ tval = Z_to_bv 64 0) \/
       (ST.instr_info_instbits info = sync_instruction_word MachineEbreak /\
        cause = exception_code ExcBreakpoint /\ tval = hart_pc h)).

Theorem scalar_exact_board_observed_software_trap_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_software_trap_input.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (fault_priv & context & fault_pc & info & cause & tval & Hwaiting & Htyped & Hcompressed &
      Hword & Hcontext & Hstandard).
  subst waiting.
  rewrite Hexit in Htyped.
  assert (Hobserve : sail_macro_observes_hart_outcome handle (input_step_no i) false
    s (board_memory sys) false trace (HTrap false cause tval)).
  { eexists. split; [exact Htyped|]. change (Some (sail_exception_outcome context) =
      Some (HTrap false cause tval)). now rewrite Hcontext. }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) false final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct Hstandard as [[Hraw [Hcause Htval]] | [Hraw [Hcause Htval]]].
  - assert (Hcause' : cause = exception_code (ecall_exception (hart_priv h))) by exact Hcause.
    assert (Htval' : tval = Z_to_bv 64 0) by exact Htval.
    rewrite Hcause', Htval' in Hobserve.
    destruct (scalar_exact_board_reachable_observed_base_trap_fetch_matches
      initial_ram disk sectors sys h s (input_step_no i) false final final_mem trace
      (exception_code (ecall_exception (hart_priv h))) (Z_to_bv 64 0)
      fault_priv context fault_pc info (sync_instruction_word MachineEcall)
      Hboundary Hfixed Hobserve Htyped Hcompressed Hraw)
      as (Hwait & txns & tlb & ic & fetched & tf & Hmatch & Hsafe).
    destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s
      (proj1 Hboundary) (proj2 (proj2 Hboundary)))
      as (Hpaging & Hsatp & _ & Hpmp_profile & Haligned & Hepc & Hsd & Hmachine & Hvec & _).
    pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s (input_step_no i)
      false final final_mem trace (exception_code (ecall_exception (hart_priv h))) (Z_to_bv 64 0)
      (proj2 (proj2 Hboundary)) Hwait Hfixed Hobserve) as Hnone.
    destruct (scalar_exact_board_software_trap_from_matched_fetch_with_controls
      sys h s (input_step_no i) ScalarExactEcall txns tlb ic fetched tf
      (proj2 (proj2 Hboundary)) Hwait Hnone Hepc Hsd (fun _ => Hmachine)
      (Hvec (exception_code (ecall_exception (hart_priv h))) ) Hmatch Hsafe)
      as (expected & expected_trace & Hsource & Hexpected & Hexpected_obs & Hclock & Hexact & Hcontrols).
    destruct Hboundary as (Hreach & Hcoherent & Hstart).
    pose proof Hmatch as Hfetch_parts.
    destruct Hfetch_parts as (Hfetch & Hbus & _ & _ & _ & _ & _).
    pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
      (sys_ram sys) txns 4 (sync_instruction_word MachineEcall)
      (decode32 (sync_instruction_word MachineEcall)) tlb ic (sys_ram sys)
      ltac:(lia) Hcoherent Hfetch Hbus) as (Hfetch_cache & _).
    set (htrap := apply_trap (set_icache (set_tlb h tlb) ic) false
      (exception_code (ecall_exception (hart_priv h))) (Z_to_bv 64 0)).
    assert (Htrap_cache : icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
    { unfold htrap, apply_trap, take_trap. cbn beta zeta. destruct (_ && _); exact Hfetch_cache. }
    pose proof Hclock as Hsteps.
    destruct Hsteps as [[Hschedule _ _] _].
    assert (Hreach_final : clos_refl_trans SysState
      (fun before after => exists event, sys_step board before event after)
      (scalar_board_reset_sys 0x80000000 initial_ram disk sectors)
      (scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys)))).
    { eapply rt_trans; [exact Hreach|]. apply scalar_exact_board_silent_steps_reachable.
      exact Hschedule. }
    assert (Hnext : boundary
      (scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))) htrap expected).
    { change (clos_refl_trans SysState
        (fun before after => exists event, sys_step board before event after)
        (scalar_board_reset_sys 0x80000000 initial_ram disk sectors)
        (scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))) /\
        icache_byte_matches_ram (sys_ram (scalar_source_board_tick
          (scalar_source_board htrap sys (sys_ram sys)))) (hart_icache htrap) /\
        R_scalar_exact_board_boundary 0x80000000
          (scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))) htrap expected).
      exact (conj Hreach_final (conj Htrap_cache Hexact)). }
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hexpected)
      as (Hwaiting_eq & Hend & Hmem & Htrace).
    exists (scalar_source_board_tick (scalar_source_board
      (apply_trap (set_icache (set_tlb h tlb) ic) false
        (exception_code (ecall_exception (hart_priv h))) (Z_to_bv 64 0)) sys (sys_ram sys))),
      (apply_trap (set_icache (set_tlb h tlb) ic) false
        (exception_code (ecall_exception (hart_priv h))) (Z_to_bv 64 0)),
      (mkHartMacroObservation (HTrap false (exception_code (ecall_exception (hart_priv h)))
        (Z_to_bv 64 0)) txns).
    split.
    + rewrite Hmem. unfold board_memory. cbn [scalar_source_board_tick scalar_source_board]. reflexivity.
    + constructor.
      * exact Hsource.
      * rewrite Hexit, Htrace. exact Hexpected_obs.
      * rewrite Hend. exact Hclock.
      * rewrite Hend. exact Hnext.
      * rewrite Hend. exact Hcontrols.
  - assert (Hcause' : cause = exception_code ExcBreakpoint) by exact Hcause.
    assert (Htval' : tval = hart_pc h) by exact Htval.
    rewrite Hcause', Htval' in Hobserve.
    destruct (scalar_exact_board_reachable_observed_base_trap_fetch_matches
      initial_ram disk sectors sys h s (input_step_no i) false final final_mem trace
      (exception_code ExcBreakpoint) (hart_pc h)
      fault_priv context fault_pc info (sync_instruction_word MachineEbreak)
      Hboundary Hfixed Hobserve Htyped Hcompressed Hraw)
      as (Hwait & txns & tlb & ic & fetched & tf & Hmatch & Hsafe).
    destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s
      (proj1 Hboundary) (proj2 (proj2 Hboundary)))
      as (Hpaging & Hsatp & _ & Hpmp_profile & Haligned & Hepc & Hsd & Hmachine & Hvec & _).
    pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s (input_step_no i)
      false final final_mem trace (exception_code ExcBreakpoint) (hart_pc h)
      (proj2 (proj2 Hboundary)) Hwait Hfixed Hobserve) as Hnone.
    destruct (scalar_exact_board_software_trap_from_matched_fetch_with_controls
      sys h s (input_step_no i) ScalarExactEbreak txns tlb ic fetched tf
      (proj2 (proj2 Hboundary)) Hwait Hnone Hepc Hsd (fun _ => Hmachine)
      (Hvec (exception_code ExcBreakpoint)) Hmatch Hsafe)
      as (expected & expected_trace & Hsource & Hexpected & Hexpected_obs & Hclock & Hexact & Hcontrols).
    destruct Hboundary as (Hreach & Hcoherent & Hstart).
    pose proof Hmatch as Hfetch_parts.
    destruct Hfetch_parts as (Hfetch & Hbus & _ & _ & _ & _ & _).
    pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
      (sys_ram sys) txns 4 (sync_instruction_word MachineEbreak)
      (decode32 (sync_instruction_word MachineEbreak)) tlb ic (sys_ram sys)
      ltac:(lia) Hcoherent Hfetch Hbus) as (Hfetch_cache & _).
    set (htrap := apply_trap (set_icache (set_tlb h tlb) ic) false
      (exception_code ExcBreakpoint) (hart_pc h)).
    assert (Htrap_cache : icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
    { unfold htrap, apply_trap, take_trap. cbn beta zeta. destruct (_ && _); exact Hfetch_cache. }
    pose proof Hclock as Hsteps.
    destruct Hsteps as [[Hschedule _ _] _].
    assert (Hreach_final : clos_refl_trans SysState
      (fun before after => exists event, sys_step board before event after)
      (scalar_board_reset_sys 0x80000000 initial_ram disk sectors)
      (scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys)))).
    { eapply rt_trans; [exact Hreach|]. apply scalar_exact_board_silent_steps_reachable.
      exact Hschedule. }
    assert (Hnext : boundary
      (scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))) htrap expected).
    { change (clos_refl_trans SysState
        (fun before after => exists event, sys_step board before event after)
        (scalar_board_reset_sys 0x80000000 initial_ram disk sectors)
        (scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))) /\
        icache_byte_matches_ram (sys_ram (scalar_source_board_tick
          (scalar_source_board htrap sys (sys_ram sys)))) (hart_icache htrap) /\
        R_scalar_exact_board_boundary 0x80000000
          (scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))) htrap expected).
      exact (conj Hreach_final (conj Htrap_cache Hexact)). }
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hexpected)
      as (Hwaiting_eq & Hend & Hmem & Htrace).
    exists (scalar_source_board_tick (scalar_source_board
      (apply_trap (set_icache (set_tlb h tlb) ic) false
        (exception_code ExcBreakpoint) (hart_pc h)) sys (sys_ram sys))),
      (apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code ExcBreakpoint) (hart_pc h)),
      (mkHartMacroObservation (HTrap false (exception_code ExcBreakpoint) (hart_pc h)) txns).
    split.
    + rewrite Hmem. unfold board_memory. cbn [scalar_source_board_tick scalar_source_board]. reflexivity.
    + constructor.
      * exact Hsource.
      * rewrite Hexit, Htrace. exact Hexpected_obs.
      * rewrite Hend. exact Hclock.
      * rewrite Hend. exact Hnext.
      * rewrite Hend. exact Hcontrols.
Qed.

End ObservedSoftwareTrap.

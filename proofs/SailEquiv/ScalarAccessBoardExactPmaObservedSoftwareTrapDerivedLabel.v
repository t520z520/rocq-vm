(** * Derive standard labels for observed base software traps *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast Hart CSR Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SailRunDeterminism SeqMacroOutcome BoundaryOutcomeAgreement
  MacroSchedule ClockBridge ScalarAccessSourceRamTrace
  IrqEquivUpdateFull
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessActiveFetchInstructionBits
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessSourceBoardMacro
  EcallEbreakEquiv EcallEbreakEquiv_ActiveMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaSoftwareTrap
  ScalarAccessBoardExactPmaObservedSoftwareTrap.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section LabelDerivation.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).
Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_software_trap_weak_input i s mem : Prop :=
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
      sail_exception_outcome context = HTrap false cause tval.

Theorem scalar_exact_board_observed_software_trap_weak_input_has_standard_labels
    i s mem :
  scalar_exact_board_observed_software_trap_weak_input i s mem ->
  @scalar_exact_board_observed_software_trap_input H initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hrun_admitted).
  split; [exact Hexit|]. split; [exact Htick|].
  intros sys h waiting final final_mem trace Hmem Hboundary Hrun.
  subst mem.
  pose (mem := board_memory sys).
  destruct (Hrun_admitted sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (fault_priv & context & fault_pc & info & cause & tval & Hwaiting & Htyped & Hcompressed &
      Hword & Hcontext).
  subst waiting. rewrite Hexit in Htyped.
  assert (Hobserve : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s mem false trace (HTrap false cause tval)).
  { eexists. split; [exact Htyped|].
    change (Some (sail_exception_outcome context) = Some (HTrap false cause tval)).
    now rewrite Hcontext. }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s mem false final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct Hword as [Hraw | Hraw].
  - assert (Hwait : hart_wait h = false /\
       exists txns tlb ic fetched tf,
         scalar_exact_board_fetch_match h
           (sample_retirement_state (sail_mip_before_callback s)) (sys_rom sys) (sys_ram sys)
           txns (FetchOk 4 (sync_instruction_word MachineEcall)
             (decode32 (sync_instruction_word MachineEcall)) tlb ic)
           (ST.F_Base (sync_instruction_word MachineEcall)) tlb fetched tf /\
         Forall scalar_ram_load_store_success txns).
    { eapply scalar_exact_board_reachable_observed_base_trap_fetch_matches.
      - exact Hboundary.
      - exact Hfixed.
      - exact Hobserve.
      - exact Htyped.
      - exact Hcompressed.
      - exact Hraw. }
    destruct Hwait as (Hwait & txns & tlb & ic & fetched & tf & Hmatch & Hsafe).
    destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s
      (proj1 Hboundary) (proj2 (proj2 Hboundary)))
      as (_ & _ & _ & _ & _ & Hepc & Hsd & Hmachine & Hvec & _).
    pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s
      (input_step_no i) false final final_mem trace cause tval
      (proj2 (proj2 Hboundary)) Hwait Hfixed Hobserve) as Hnone.
    destruct (scalar_exact_board_software_trap_from_matched_fetch_with_controls
      sys h s (input_step_no i) ScalarExactEcall txns tlb ic fetched tf
      (proj2 (proj2 Hboundary)) Hwait Hnone Hepc Hsd (fun _ => Hmachine)
      (Hvec (exception_code (ecall_exception (hart_priv h)))) Hmatch Hsafe)
      as (expected & expected_trace & Hsource & Hexpected & Hexpected_obs & _ & _ & _).
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Hfixed Hexpected) as (_ & _ & _ & Htrace).
    rewrite Htrace in Hobserve.
    pose proof (sail_macro_hart_outcome_unique handle (input_step_no i) false (fun _ => true)
      s mem false expected mem expected_trace (HTrap false cause tval)
      (HTrap false (exception_code (ecall_exception (hart_priv h))) (Z_to_bv 64 0))
      Hexpected Hobserve Hexpected_obs) as Hlabels.
    injection Hlabels as Hcause Htval. subst cause tval.
    exists fault_priv, context, fault_pc, info,
      (exception_code (ecall_exception (hart_priv h))), (Z_to_bv 64 0).
    rewrite Hexit.
    split; [reflexivity|]. split; [exact Htyped|].
    split; [exact Hcompressed|]. split.
    + rewrite Hraw. left. reflexivity.
    + split; [exact Hcontext|]. left. split; [exact Hraw|].
      split; reflexivity.
  - assert (Hwait : hart_wait h = false /\
       exists txns tlb ic fetched tf,
         scalar_exact_board_fetch_match h
           (sample_retirement_state (sail_mip_before_callback s)) (sys_rom sys) (sys_ram sys)
           txns (FetchOk 4 (sync_instruction_word MachineEbreak)
             (decode32 (sync_instruction_word MachineEbreak)) tlb ic)
           (ST.F_Base (sync_instruction_word MachineEbreak)) tlb fetched tf /\
         Forall scalar_ram_load_store_success txns).
    { eapply scalar_exact_board_reachable_observed_base_trap_fetch_matches.
      - exact Hboundary.
      - exact Hfixed.
      - exact Hobserve.
      - exact Htyped.
      - exact Hcompressed.
      - exact Hraw. }
    destruct Hwait as (Hwait & txns & tlb & ic & fetched & tf & Hmatch & Hsafe).
    destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s
      (proj1 Hboundary) (proj2 (proj2 Hboundary)))
      as (_ & _ & _ & _ & _ & Hepc & Hsd & Hmachine & Hvec & _).
    pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s
      (input_step_no i) false final final_mem trace cause tval
      (proj2 (proj2 Hboundary)) Hwait Hfixed Hobserve) as Hnone.
    destruct (scalar_exact_board_software_trap_from_matched_fetch_with_controls
      sys h s (input_step_no i) ScalarExactEbreak txns tlb ic fetched tf
      (proj2 (proj2 Hboundary)) Hwait Hnone Hepc Hsd (fun _ => Hmachine)
      (Hvec (exception_code ExcBreakpoint)) Hmatch Hsafe)
      as (expected & expected_trace & Hsource & Hexpected & Hexpected_obs & _ & _ & _).
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Hfixed Hexpected) as (_ & _ & _ & Htrace).
    rewrite Htrace in Hobserve.
    pose proof (sail_macro_hart_outcome_unique handle (input_step_no i) false (fun _ => true)
      s mem false expected mem expected_trace (HTrap false cause tval)
      (HTrap false (exception_code ExcBreakpoint) (hart_pc h))
      Hexpected Hobserve Hexpected_obs) as Hlabels.
    injection Hlabels as Hcause Htval. subst cause tval.
    exists fault_priv, context, fault_pc, info,
      (exception_code ExcBreakpoint), (hart_pc h).
    rewrite Hexit.
    split; [reflexivity|]. split; [exact Htyped|].
    split; [exact Hcompressed|]. split.
    + rewrite Hraw. right. reflexivity.
    + split; [exact Hcontext|]. right. split; [exact Hraw|].
      split; reflexivity.
Qed.

Theorem scalar_exact_board_observed_software_trap_weak_input_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_software_trap_weak_input.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hpmm Hweak Hrun.
  pose proof (scalar_exact_board_observed_software_trap_weak_input_has_standard_labels
    i s (board_memory sys) Hweak) as Hstandard.
  exact (scalar_exact_board_observed_software_trap_outcome_matcher
    initial_ram disk sectors i sys h s waiting final final_mem trace
    Hboundary Hpmm Hstandard Hrun).
Qed.

End LabelDerivation.

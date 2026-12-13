(** * Give served aligned AMO an exact retirement label without a paired fetch input *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Decode Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule AmoEquivRam
  ScalarAccessAmoEncoding ScalarAccessAmoDecodeComplete
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBaseAluSchedule
  ScalarAccessBoardExactPmaObservedAmo.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ExactObservedAmo.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_amo_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info aw op aq rl rd rs1 rs2,
      let raw := ST.instr_info_instbits info in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      decode32 raw = Some (I_AMO aw op aq rl rd rs1 rs2) /\
      (forall fetch_txns fetch_tlb ic,
        fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) fetch_tlb ic) ->
        scalar_exact_board_served_amo_route sys h aw op rs1 rs2 fetch_tlb ic).

Theorem scalar_exact_board_observed_amo_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_amo_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hrun)
    as (info & aw & op & aq & rl & rd & rs1 & rs2 & Htyped & Hcompressed & Hdecode & Hpolicy).
  pose proof (scalar_decoded_amo_is_symbolic _ aw op aq rl rd rs1 rs2 Hdecode) as Hbits.
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite <- Hactive in Htyped.
  destruct (scalar_exact_board_reachable_observed_amo_retires
    initial_ram disk sectors i sys h s waiting final final_mem trace
    info aw op aq rl rd rs1 rs2 (conj Hinvariant Hpmm) Hfixed Hretired Htyped Hcompressed Hbits)
    as (sys' & h' & fetch_txns & walk & pa & Hlabel & Hclock & Hnext & _ & Hmemory & Hcontrols).
  - intros fetch_txns fetch_tlb ic Hfetch.
    rewrite <- Hbits in Hfetch. exact (Hpolicy fetch_txns fetch_tlb ic Hfetch).
  - set (w := atomic_width_to_access aw).
    set (txn := (BusAMO pa w op (read_xreg h rs2), BusOk (sail_amo_old_word (sys_ram sys) pa w))).
    exists sys', h', (mkHartMacroObservation HRetired (fetch_txns ++ walk ++ [txn])).
    split; [exact Hmemory|].
    constructor; [exact Hlabel| |exact Hclock|exact Hnext|exact Hcontrols].
    now rewrite Hexit.
Qed.

End ExactObservedAmo.

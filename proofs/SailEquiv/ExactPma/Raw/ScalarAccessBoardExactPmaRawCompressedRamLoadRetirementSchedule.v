(** * Admit witness-free compressed RAM LOAD retirements under the computed access plan to labelled RAM replay *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaFetchTotal
  IrqEquivUpdateFull ScalarAccessUpdateMip ClockBridge
  ScalarAccessBoardExactPmaObservedCompressedRamLoad.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ObservedCompressedRamLoadRetirement.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_compressed_ram_load_retirement_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s mem waiting trace HRetired /\
    forall info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) ->
      ST.instr_info_compressed info = true /\
      forall half fetch_txns tlb ic fetched t_fetch,
        ST.instr_info_instbits info = bv_zero_extend 32 half ->
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        scalar_exact_board_compressed_ram_load_policy sys h half tlb ic fetched.

Theorem scalar_exact_board_observed_compressed_ram_load_retirement_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_compressed_ram_load_retirement_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hrun)
    as (Hretired & Hpolicy).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  pose proof Hretired as Hretired_fixed.
  rewrite Hexit in Hretired_fixed, Hpolicy.
  destruct (scalar_exact_board_reachable_observed_compressed_ram_load_retires
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    Hinvariant (fun _ => Hpmm) Hfixed Hretired_fixed Hpolicy)
    as (info & half & fetch_txns & tlb & ic & tlb2 & data_txns & retired &
      _ & _ & _ & _ & _ & _ & _ & Hsource & Hclock & Hnext & _ & Hmemory & Hcontrols & _).
  set (sys' := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys))).
  exists sys', retired, (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)).
  split; [exact Hmemory|]. constructor; assumption.
Qed.

Theorem scalar_exact_board_ram_outcome_matcher_admits_compressed_ram_load_retirement admissible :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors admissible ->
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    (fun i s mem => admissible i s mem \/
      scalar_exact_board_observed_compressed_ram_load_retirement_input i s mem).
Proof.
  intros Hprior i sys h s waiting final final_mem trace Hinvariant Hpmm [Hold | Hword] Hrun.
  - exact (Hprior i sys h s waiting final final_mem trace Hinvariant Hpmm Hold Hrun).
  - exact (scalar_exact_board_observed_compressed_ram_load_retirement_matcher
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hword Hrun).
Qed.

End ObservedCompressedRamLoadRetirement.

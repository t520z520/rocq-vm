(** * Cold-reset source and Sail FENCE.I retirement with slot 16 safety *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailMacro SailRunDeterminism SailPhysicalBus SailScalarPhysicalBus
  BareFetch SeqMacroOutcome BoundaryOutcomeAgreement ClockBridge IrqEquivUpdateFull PCBridge TryStepSuccess
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessExactBoardResetFenceIRawRetired
  ScalarAccessExactBoardResetFenceIRawSource
  ScalarAccessExactBoardResetFenceISlot16.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_raw_fencei_lean_pair `{FloatOps} ram disk sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let cfg := board_to_platform_cfg board 0 in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let raw := ram_word32 ram (hart_pc h) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let final := tick_clock_state (successful_try_step_state
    (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4))) in
  decode32 raw = Some I_FenceI ->
  exists fetch_txns trace,
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation HRetired fetch_txns)
      (set_sbuf
        (retire_to (set_icache (set_tlb h (hart_tlb h)) ∅)
          (bv_add_Z (hart_pc h) 4)) []) ram /\
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) 0 false
      s mem false trace HRetired /\
    sail_pc final = bv_add_Z (hart_pc h) 4 /\
    Forall scalar_pmp_slot16_event_safe trace /\
    scalar_pmp_slot16_not_tor_locked final /\
    (forall waiting actual actual_mem actual_trace,
      sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
        s mem waiting actual actual_mem actual_trace ->
      waiting = false /\ actual = final /\ actual_mem = mem /\ actual_trace = trace).
Proof.
  intros board sys h cfg s mem raw sampled final Hdecode.
  destruct (scalar_exact_board_reset_raw_fencei_source_round
    ram disk sectors Hdecode) as (fetch_txns & Hsource).
  destruct (scalar_exact_board_reset_fencei_sail_retired
    ram disk sectors Hdecode) as (trace & Hrun & Hretired & Hpc).
  destruct (scalar_exact_board_reset_fencei_actual_slot16_safe
    ram disk sectors false final mem trace Hdecode Hrun) as (Hsafe & Hguard).
  exists fetch_txns, trace.
  split; [exact Hsource|]. split; [exact Hrun|].
  split; [exact Hretired|]. split; [exact Hpc|].
  split; [exact Hsafe|]. split; [exact Hguard|].
  intros waiting actual actual_mem actual_trace Hactual.
  exact (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun).
Qed.

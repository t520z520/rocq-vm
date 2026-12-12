(** * Exact cold-reset FENCE.I retirement and slot-16 safety *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIGeneratedDecode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetFenceISlot16Focused.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus SailScalarPhysicalBus PCBridge.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import BareFetch BoardMmioTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.

From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetFenceIRawExactPair.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_fencei_raw_exact_pair_slot16_safe
    `{FloatOps} ram disk sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let raw := ram_word32 ram (hart_pc h) in
  decode32 raw = Some I_FenceI ->
  exists sys' h' final trace fetch_txns,
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false final mem trace /\
    hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h (sys_ram sys)
      (mkHartMacroObservation HRetired fetch_txns) h' (sys_ram sys) /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) 0 false
      s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board 0 sys h s sys' h' final /\
    R_scalar_exact_board_boundary 0x80000000 sys' h' final /\
    scalar_board_controls_preserved s final /\
    board_mmio_trace board fetch_txns = [] /\
    hart_icache h' = ∅ /\ hart_pc h' = bv_add_Z (hart_pc h) 4 /\
    sail_pc final = bv_add_Z (hart_pc h) 4 /\
    Forall scalar_pmp_slot16_event_safe trace /\
    scalar_pmp_slot16_not_tor_locked final /\
    (forall w f fm tr,
      sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
        s mem w f fm tr ->
      w = false /\ f = final /\ fm = mem /\ tr = trace /\
      sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) 0 false
        s mem w tr HRetired).
Proof.
  intros board sys h s mem raw Hdecode.
  destruct (scalar_exact_board_reset_fencei_raw_exact_pair ram disk sectors Hdecode)
    as (sys' & h' & final & trace & fetch_txns & Hrun & Hsource & Hretired
      & Hclock & Hexact & Hcontrols & Hmmio & Hicache & Hhart_pc & Hsail_pc & Hdet).
  destruct (scalar_exact_board_reset_fencei_actual_slot16_safe_focused
    ram disk sectors false final mem trace Hdecode Hrun) as (Hsafe & Hguard).
  exists sys', h', final, trace, fetch_txns.
  split; [exact Hrun|].
  split; [exact Hsource|].
  split; [exact Hretired|].
  split; [exact Hclock|].
  split; [exact Hexact|].
  split; [exact Hcontrols|].
  split; [exact Hmmio|].
  split; [exact Hicache|].
  split; [exact Hhart_pc|].
  split; [exact Hsail_pc|].
  split; [exact Hsafe|].
  split; [exact Hguard|].
  exact Hdet.
Qed.

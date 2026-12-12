(** Replay an admitted Sail suffix after the paired cold-reset ECALL/EBREAK. *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Operators_mwords.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailMacro SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScalarAccessBoardExactPma ScalarAccessBoardInitialBare
  ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRamOutcomePrefix ScalarAccessExactBoardResetSyncStrengthened
  EcallEbreakEquiv_ActiveMacro ScalarAccessResetSyncEndpointFields BareFetch PCBridge ClockBridge RamChunks
  IrqEquivUpdateFull PrivEquiv_MretSretMacro.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_replay_after_reset_sync
    `{FloatOps} ram disk sectors (k : MachineSyncInstruction) admissible
    inputs boundaries sf memf :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let pc := sail_pc sampled in
  let first := scalar_reset_sync_sail_endpoint
    (put_sail_nextpc sampled (@add_vec_int 64 pc 4)) pc k in
  let label := HTrap false (sync_instruction_cause k)
    (sync_instruction_tval k (hart_pc h)) in
  let observation := mkHartMacroObservation label (fetch32_txns ram (hart_pc h)) in
  let i := {| input_irqs := derive_irqs board sys 0;
    input_mtime := clint_mtime (sys_clint sys); input_step_no := 0;
    input_exit_wait := false; input_tick := fun _ => true |} in
  ram_word32 ram (hart_pc h) = sync_instruction_word k ->
  scalar_exact_board_ram_outcome_matcher ram disk sectors admissible ->
  sail_macro_schedule handle admissible first (memory sys) inputs boundaries sf memf ->
  exists sys1 trace sysf hf observations,
    scalar_exact_board_ram_outcome_schedule ram disk sectors sys h s
      (i :: inputs) ((false, first, memory sys1, trace) :: boundaries)
      (observation :: observations) sysf hf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    scalar_pmm_disabled sf PrivM /\ memf = memory sysf.
Proof.
  intros sys h s sampled pc first label observation i Hword Hmatch Hsuffix.
  destruct (scalar_exact_board_reset_sync_source_actual_canonical
      ram disk sectors k Hword)
    as (filled & sys1 & h1 & trace & Htrap_h & Hsys1 & Hlabelled & _Hsilent
      & _Hrelaxed & _Hmmio & Hinvariant & _Hboundary & Hrun & Hobs
      & _Hsafe & _Hguard & Hclocked & Hcontrols).
  assert (Hround : scalar_exact_board_ram_outcome_round ram disk sectors i sys h s
    false sys1 h1 first trace observation).
  { constructor.
    - change (hart_labeled_macro_step Sv39.translate_addr_direct
        (board_to_platform_cfg board 0) (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) (ram_bus_step (vb_ram_base board) (vb_ram_size board))
        h (sys_ram sys) observation h1 (sys_ram sys1)).
      rewrite Hsys1. exact Hlabelled.
    - exact Hobs.
    - exact Hclocked.
    - exact Hinvariant.
    - exact Hcontrols. }
  destruct (scalar_exact_board_replay_after_reset_ram_round ram disk sectors admissible
    first observation trace sys1 h1 inputs boundaries sf memf Hrun Hround Hmatch Hsuffix)
    as (sysf & hf & observations & Hschedule & Hfinal).
  exists sys1, trace, sysf, hf, observations. exact (conj Hschedule Hfinal).
Qed.

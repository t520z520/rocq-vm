(** The paired cold-reset LUI round with one clock tick. *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Decode.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessExactBoardResetLuiBoundaryFocused ScalarAccessExactBoardResetLuiSourceLabelledRelaxed
  ScalarAccessBoardInitialBare BareFetch ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessSourceBoardMacro DirectRelaxedBoard
  ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  SailBridge SailMacro BoundaryOutcomeAgreement SailPhysicalBus SailScalarPhysicalBus
  PCBridge ClockBridge PrivEquiv_MretSretMacro IrqEquivUpdateFull TryStepSuccess
  XRegBridge SeqMacroOutcome BoardMmioTrace DecodeEquiv_Upper ExecEquiv_Upper.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_lui_synchronized_endpoint
    `{FloatOps} ram disk sectors (imm : bv 20) (rd : reg_id)
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) = encode_upper ST.LUI imm rd) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4) in
  let final := tick_clock_state (successful_try_step_state
    (sail_xwrite entry rd (upper_imm imm))) in
  exists filled sys' h' trace,
    h' = retire_to (write_xreg (set_icache (set_tlb h (hart_tlb h)) filled)
      rd (upper_imm imm)) (bv_add_Z (hart_pc h) 4) /\
    sys' = scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) /\
    hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      h (sys_ram sys) (mkHartMacroObservation HRetired (fetch32_txns ram (hart_pc h)))
      h' (sys_ram sys') /\
    clos_refl_trans SysState
      (fun before after => sys_step board before EvSilent after) sys sys' /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sys' /\
    board_mmio_trace board (fetch32_txns ram (hart_pc h)) = [] /\
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      0 false s mem false trace HRetired /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sys' h' final /\
    scalar_board_clocked_macro_execution board 0 sys h s sys' h' final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board sys h s mem sampled entry final.
  pose proof (scalar_exact_board_reset_lui_source_labelled_relaxed_round
    ram disk sectors imm rd Hword) as Hsource.
  cbv zeta in Hsource.
  destruct Hsource as (filled & sys' & h' & Hhart & Hsys & Hlabelled & Hsilent & Hschedule & Hempty & Hcache).
  rewrite Hsys, Hhart in Hsilent.
  pose proof (scalar_exact_board_reset_lui_final_boundary_focused
    ram disk sectors imm rd filled Hword Hsilent) as Hround.
  cbv zeta in Hround.
  destruct Hround as (trace & Hrun & Hobs & Hnext & Hclock & Hcontrols).
  assert (Hinvariant : scalar_exact_board_fetch_fault_invariant ram disk sectors sys' h' final).
  { unfold scalar_exact_board_fetch_fault_invariant.
    split.
    - apply scalar_exact_board_silent_steps_reachable. rewrite Hsys, Hhart. exact Hsilent.
    - split; [exact Hcache|]. rewrite Hsys, Hhart. exact Hnext. }
  exists filled, sys', h', trace.
  rewrite Hsys, Hhart.
  rewrite Hhart in Hlabelled.
  rewrite Hsys, Hhart in Hschedule, Hinvariant.
  split; [reflexivity|]. split; [reflexivity|].
  refine (conj Hlabelled (conj Hsilent (conj Hschedule (conj Hempty _)))).
  exact (conj Hrun (conj Hobs (conj Hinvariant (conj Hclock Hcontrols)))).
Qed.

Theorem scalar_exact_board_reset_lui_synchronized
    `{FloatOps} ram disk sectors (imm : bv 20) (rd : reg_id)
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) = encode_upper ST.LUI imm rd) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4) in
  let final := tick_clock_state (successful_try_step_state
    (sail_xwrite entry rd (upper_imm imm))) in
  exists sys' h' trace,
    hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      h (sys_ram sys) (mkHartMacroObservation HRetired (fetch32_txns ram (hart_pc h)))
      h' (sys_ram sys') /\
    clos_refl_trans SysState
      (fun before after => sys_step board before EvSilent after) sys sys' /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sys' /\
    board_mmio_trace board (fetch32_txns ram (hart_pc h)) = [] /\
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      0 false s mem false trace HRetired /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sys' h' final /\
    scalar_board_clocked_macro_execution board 0 sys h s sys' h' final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board sys h s mem sampled entry final.
  destruct (scalar_exact_board_reset_lui_synchronized_endpoint ram disk sectors imm rd Hword)
    as (filled & sys' & h' & trace & Hhart & Hsys & Hround).
  now exists sys', h', trace.
Qed.

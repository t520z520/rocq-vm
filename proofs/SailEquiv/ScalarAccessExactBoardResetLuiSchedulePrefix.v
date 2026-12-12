(** Replay an admitted Sail suffix after the paired cold-reset LUI. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions decidable.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailPhysicalBus SailScalarPhysicalBus SailMacro SailIrqUpdate MacroSchedule
  SeqMacroOutcome ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRamOutcomeScheduleAppend
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessExactBoardResetLuiSynchronized
  ScalarAccessExactBoardResetRegisterSuccessorFetch ScalarAccessExactBoardBareRvcRamSchedule
  ScalarAccessExactBoardBareRvcRamProgram BareFetch PCBridge ClockBridge
  TryStepSuccess IrqEquivUpdateFull PrivEquiv_MretSretMacro XRegBridge DecodeEquiv_Upper ExecEquiv_Upper
  ScalarAccessPointerMask ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardMachinePmmLegalize.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_replay_after_reset_lui
    `{FloatOps} ram disk sectors (imm : bv 20) (rd : reg_id) admissible
    inputs boundaries sf memf :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4) in
  let first := tick_clock_state (successful_try_step_state (sail_xwrite entry rd (upper_imm imm))) in
  let i := {| input_irqs := derive_irqs board sys 0;
    input_mtime := clint_mtime (sys_clint sys); input_step_no := 0;
    input_exit_wait := false; input_tick := fun _ => true |} in
  let observation := mkHartMacroObservation HRetired (fetch32_txns ram (hart_pc h)) in
  ram_word32 ram (hart_pc h) = encode_upper ST.LUI imm rd ->
  scalar_exact_board_ram_outcome_matcher ram disk sectors admissible ->
  sail_macro_schedule handle admissible first (memory sys) inputs boundaries sf memf ->
  exists sys1 trace sysf hf observations,
    scalar_exact_board_ram_outcome_schedule ram disk sectors sys h s
      (i :: inputs) ((false, first, memory sys1, trace) :: boundaries)
      (observation :: observations) sysf hf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    scalar_pmm_disabled sf PrivM /\ memf = memory sysf.
Proof.
  intros sys h s sampled entry first i observation Hword Hmatch Hsuffix.
  destruct (scalar_exact_board_reset_lui_synchronized_endpoint
    ram disk sectors imm rd Hword)
    as (filled & sys1 & h1 & trace & Hhart & Hsys & Hlabelled &
      Hsilent & Hschedule & Hempty & Hrun & Hobs & Hinvariant & Hclock & Hcontrols).
  assert (Hmem : memory sys1 = memory sys).
  { rewrite Hsys. reflexivity. }
  assert (Hround : scalar_exact_board_ram_outcome_round ram disk sectors i sys h s
    false sys1 h1 first trace observation).
  { constructor; [exact Hlabelled|exact Hobs|exact Hclock|exact Hinvariant|exact Hcontrols]. }
  assert (Hpmm : scalar_pmm_disabled first PrivM).
  { eapply scalar_board_machine_pmm_disabled_of_controls; [exact Hcontrols|].
    exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000). }
  destruct (scalar_exact_board_replay_ram_outcome_schedule ram disk sectors admissible
    first (memory sys) inputs boundaries sf memf Hmatch Hsuffix sys1 h1 (eq_sym Hmem)
    Hinvariant Hpmm)
    as (sysf & hf & observations & Htail & Hfinal).
  exists sys1, trace, sysf, hf, observations.
  split; [|exact Hfinal].
  eapply ScalarRamOutcomeScheduleNext; [|exact Hround|exact Htail].
  change (sail_macro_step handle 0 false (fun _ => true)
    s (memory sys) false first (memory sys1) trace).
  rewrite Hmem. exact Hrun.
Qed.

(** Replay an admitted Sail suffix after the paired cold-reset C.ADDI. *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Operators_mwords.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast Hart IntArith Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailMacro SailRunDeterminism SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScalarAccessBoardExactPma ScalarAccessBoardInitialBare
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardMachinePmmLegalize ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRamOutcomePrefix
  ScalarAccessExactBoardResetCAddiPaired RvcDecode BareFetch RamChunks PCBridge ClockBridge
  TryStepSuccess IrqEquivUpdateFull PrivEquiv_MretSretMacro XRegBridge
  RvcAddiComposition.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_replay_after_reset_c_addi
    `{FloatOps} ram disk sectors (half : word16) (imm : bv 6) (rd : reg_id) admissible
    inputs boundaries sf memf :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 2) in
  let first := tick_clock_state (successful_try_step_state (sail_xwrite entry rd (eval_alu64 AluADD (read_xreg h rd) (sext64 imm)))) in
  let i := {| input_irqs := derive_irqs board sys 0;
    input_mtime := clint_mtime (sys_clint sys); input_step_no := 0;
    input_exit_wait := false; input_tick := fun _ => true |} in
  let observation := mkHartMacroObservation HRetired [ram_read_txn ram RFetch (hart_pc h, W2)] in
  rvc_ci_fields half imm rd ->
  ST.Regidx rd <> ST.Regidx rvc_x0 ->
  ram_half ram (hart_pc h) = half ->
  scalar_exact_board_ram_outcome_matcher ram disk sectors admissible ->
  sail_macro_schedule handle admissible first (memory sys) inputs boundaries sf memf ->
  exists sys1 trace sysf hf observations,
    scalar_exact_board_ram_outcome_schedule ram disk sectors sys h s
      (i :: inputs) ((false, first, memory sys1, trace) :: boundaries)
      (observation :: observations) sysf hf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    scalar_pmm_disabled sf PrivM /\ memf = memory sysf.
Proof.
  intros sys h s sampled entry first i observation Hfields Hnonzero Hhalf Hmatch Hsuffix.
  destruct (scalar_exact_board_reset_c_addi_paired ram disk sectors half imm rd Hfields Hnonzero Hhalf)
    as (sys1 & h1 & trace & Hrun & Hobs & Hlabelled & _ & _ & _ &
        Hinvariant & Hclock & Hcontrols).
  assert (Hround : scalar_exact_board_ram_outcome_round ram disk sectors i sys h s
    false sys1 h1 first trace observation).
  { constructor; [exact Hlabelled|exact Hobs|exact Hclock|exact Hinvariant|exact Hcontrols]. }
  destruct (scalar_exact_board_replay_after_reset_ram_round ram disk sectors admissible
    first observation trace sys1 h1 inputs boundaries sf memf Hrun Hround Hmatch Hsuffix)
    as (sysf & hf & observations & Hschedule & Hfinal).
  exists sys1, trace, sysf, hf, observations. exact (conj Hschedule Hfinal).
Qed.

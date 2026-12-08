(** * Recover a clocked misaligned CLINT doubleword STORE after an optional word commit from its typed trap observation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  BoardMmioTrace ScalarAccessLoadRawDecode ScalarAccessSourceBoardMacro
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessActiveFetchInstructionBits ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintWordMisalignedLoadData ScalarAccessRvcOrdinaryStoreDecode
  ScalarAccessBoardExactPmaClintW8PlusFourLoadSource ScalarAccessBoardExactPmaClintW8PlusFourStoreSource
  ScalarAccessBoardExactPmaClintW8PlusFourStoreRound ScalarAccessBoardExactPmaObservedCompressedTrapFetch
  ScalarAccessBoardExactPmaCompressedClintW8PlusFourStoreRound.

From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_compressed_clint_w8_plus_four_store_route target h (half : word16) : Prop :=
  let encoding := rvc_ordinary_store_encoding half in
  let addr := scalar_clint_w8_plus_four_load_addr target in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  rvc_ordinary_store_bits half /\
  rvc_store_width encoding = W8 /\
  bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding)) = addr /\
  eff = PrivM /\
  pmp_check (csr_pmp cs) eff addr W4 AccStore = true /\
  pmp_check (csr_pmp cs) eff (bv_add_Z addr 4) W4 AccStore = true.

Definition scalar_exact_board_observed_compressed_clint_w8_plus_four_store_fault_input `{FloatOps} initial_ram disk sectors target i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = true /\
      forall half, ST.instr_info_instbits info = bv_zero_extend 32 half ->
        scalar_exact_board_compressed_clint_w8_plus_four_store_route target h half.

Theorem scalar_exact_board_observed_compressed_clint_w8_plus_four_store_fault_round `{FloatOps}
    initial_ram disk sectors target i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_compressed_clint_w8_plus_four_store_fault_input initial_ram disk sectors target i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists rs2 fetch_txns sys' h',
    let fault := scalar_clint_w8_plus_four_fault_addr target in
    let txns := scalar_clint_w8_plus_four_store_txns target (read_xreg h rs2) in
    let written := scalar_clint_w8_plus_four_store_sys target sys (read_xreg h rs2) in
    let obs := mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) fault)
      (fetch_txns ++ txns) in
    board_mmio_trace board (macro_bus_trace obs) = board_mmio_trace board txns /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0)) h sys obs h' written /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i) s (board_memory sys)
      waiting trace (macro_boundary_outcome obs) /\
    final_mem = board_memory sys' /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final.
Proof.
  intros Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & fault_priv & context & fault_pc & Htyped & Hcompressed & Hroute).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  set (trap := ST.ExceptionContext_trap context).
  set (cause := uint (Sail.exceptionType_bits_forwards trap)).
  set (address := Sail.tval (Sail.xtval_exception_value trap (ST.ExceptionContext_excinfo context))).
  assert (Hobserve : sail_macro_observes_hart_outcome handle (input_step_no i) false
    s (board_memory sys) waiting trace (HTrap false cause address)).
  { unfold sail_macro_observes_hart_outcome; rewrite Hactive.
    eexists. split; [exact Htyped|reflexivity]. }
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace cause address
    (ST.Trap (fault_priv, context, fault_pc)) info (proj1 Hboundary) Hrun Hobserve
    ltac:(now rewrite Hactive) Hcompressed)
    as (Hwait & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatching & _).
  destruct (Hroute half Hbits) as (Hform & Hwidth & Haddr & Hmachine & Hallow & Hafter).
  destruct (scalar_exact_board_compressed_clint_w8_plus_four_store_fault_from_matched_fetch
    initial_ram disk sectors target sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
    waiting final final_mem trace cause address Hboundary Hwait Hform Hwidth Hmatching Haddr Hmachine Hallow Hafter
    Hrun Hobserve) as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  exists (rvc_store_data_register (rvc_ordinary_store_encoding half)), fetch_txns. do 2 eexists.
  split; [exact Hmmio|]. split; [exact Hsource|].
  split; [now rewrite Hexit|]. exact (conj Hmemory (conj Hclock Hnext)).
Qed.


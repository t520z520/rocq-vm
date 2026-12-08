(** * MMIO replay for compressed narrow CLINT split stores under either PMP outcome *)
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
  ScalarAccessBoardExactPmaObservedCompressedTrapFetch ScalarAccessRvcOrdinaryLoadDecode ScalarAccessRvcOrdinaryStoreDecode.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintSplitWindowSource
  ScalarAccessBoardExactPmaCompressedClintNarrowSplitPmpStoreRound.

From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintNarrowSplitStoreClassify
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaCompressedClintSplitWindowStoreRound ScalarAccessBoardExactPmaMmioTraceReplay.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_compressed_clint_narrow_split_store_fault_cases_route (addr : paddr) (chunk : AccessWidth) h (half : word16) : Prop :=
  let encoding := rvc_ordinary_store_encoding half in
  rvc_ordinary_store_bits half /\
  scalar_clint_window_narrow_split addr (rvc_store_width encoding) chunk /\
  bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding)) = addr /\
  effective_priv (hart_csr h) (hart_priv h) AccStore = PrivM.

Definition scalar_exact_board_observed_compressed_clint_narrow_split_store_fault_cases_input `{FloatOps} initial_ram disk sectors (addr : paddr) (chunk : AccessWidth) i s mem : Prop :=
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
        scalar_exact_board_compressed_clint_narrow_split_store_fault_cases_route addr chunk h half.

Theorem scalar_exact_board_observed_compressed_clint_narrow_split_store_fault_cases_mmio_matcher
    `{FloatOps} initial_ram disk sectors addr chunk :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_clint_narrow_split_store_fault_cases_input initial_ram disk sectors addr chunk).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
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
  destruct (Hroute half Hbits) as (Hform & Hscope & Haddr & Hmachine).
  set (encoding := rvc_ordinary_store_encoding half).
  destruct (scalar_clint_narrow_split_store_pmp_cases addr (rvc_store_width encoding) chunk (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccStore))
    as [Hall | (denied & Hidx & Hdenied & Hbefore)].
  - destruct (scalar_exact_board_compressed_clint_split_window_store_fault_from_matched_fetch
      initial_ram disk sectors addr chunk sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
      waiting final final_mem trace cause address Hboundary Hwait Hform Hscope Hmatching Haddr Hmachine Hall
      Hrun Hobserve) as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
    set (txn := scalar_clint_window_store_fault_txn addr chunk
      (read_xreg h (rvc_store_data_register encoding))).
    do 2 eexists.
    exists (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) addr)
      (fetch_txns ++ [txn])).
    split; [exact Hmemory|]. split; [exact Hnext|].
    eapply ScalarMmioTraceStoreFault with (prefix := []) (fault := addr) (width := chunk)
      (value := mmio_store_word chunk (le_bytes_to_word64 (word_to_le_bytes chunk (read_xreg h (rvc_store_data_register encoding)))))
      (tval := addr) (after_store := sys).
    + exact Hsource.
    + constructor.
    + exact Hmmio.
    + reflexivity.
    + now rewrite Hexit.
    + exact Hclock.
  - destruct (scalar_exact_board_compressed_clint_narrow_split_store_pmp_fault_from_matched_fetch
      initial_ram disk sectors addr chunk denied sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
      waiting final final_mem trace cause address Hboundary Hwait Hform Hmatching Hscope Hidx Haddr Hmachine Hbefore Hdenied
      Hrun Hobserve) as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
    set (fault := bv_add_Z addr (Z.of_nat denied * width_bytes_Z chunk)).
    do 2 eexists.
    exists (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) fault) fetch_txns).
    split; [exact Hmemory|]. split; [exact Hnext|].
    eapply ScalarMmioTraceNoDeviceStoreFault with (fault := fault).
    + exact Hsource.
    + exact Hmmio.
    + reflexivity.
    + now rewrite Hexit.
    + exact Hclock.
Qed.

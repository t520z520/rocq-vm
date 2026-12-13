(** * MMIO replay for narrow CLINT split stores under either PMP outcome *)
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
  ScalarAccessBoardExactPmaClintNarrowLoadFault ScalarAccessBoardExactPmaClintNarrowFaultRound.

From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessStoreRawDecode
  ScalarAccessBoardExactPmaClintSplitWindowSource ScalarAccessBoardExactPmaClintNarrowWindowRound
  ScalarAccessBoardExactPmaClintNarrowSplitPmpStoreRound.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintNarrowSplitStoreClassify
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintSplitWindowRound ScalarAccessBoardExactPmaMmioTraceReplay.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_clint_narrow_split_store_fault_cases_input `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc addr w chunk rs1 rs2 delta,
      let raw := ST.instr_info_instbits info in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccStore in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = false /\
      bv_extract 0 7 raw = Z_to_bv 7 0x23 /\
      decode32 raw = Some (I_Store w rs1 rs2 delta) /\
      scalar_clint_window_narrow_split addr w chunk /\
      bv_add (read_xreg h rs1) delta = addr /\
      eff = PrivM.

Theorem scalar_exact_board_observed_clint_narrow_split_store_fault_cases_mmio_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_clint_narrow_split_store_fault_cases_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & fault_priv & context & fault_pc & addr & w & chunk & rs1 & rs2 & delta &
      Htyped & Hcompressed & Hop & Hdecode & Hscope & Haddr & Hmachine).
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
  set (raw := ST.instr_info_instbits info) in *.
  destruct (scalar_exact_board_reachable_observed_base_trap_fetch_matches initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace cause address fault_priv context fault_pc
    info raw (proj1 Hboundary) Hrun Hobserve ltac:(now rewrite Hactive) Hcompressed eq_refl)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & _).
  destruct (scalar_store_raw_decode raw w rs1 rs2 delta Hop Hdecode) as (imm & Hraw & ->).
  rewrite Hraw in Hmatching.
  destruct (scalar_clint_narrow_split_store_pmp_cases addr w chunk (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccStore))
    as [Hall | (denied & Hidx & Hdenied & Hbefore)].
  - destruct (scalar_exact_board_clint_split_window_store_fault_from_matched_fetch addr w chunk initial_ram disk sectors
      sys h s (input_step_no i) imm rs1 rs2 tlb ic fetch_txns fetched t_fetch
      waiting final final_mem trace cause address Hboundary Hwait Hmatching Hscope Haddr Hmachine Hall
      Hrun Hobserve) as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
    set (txn := scalar_clint_window_store_fault_txn addr chunk (read_xreg h rs2)).
    do 2 eexists.
    exists (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) addr)
      (fetch_txns ++ [txn])).
    split; [exact Hmemory|]. split; [exact Hnext|].
    eapply ScalarMmioTraceStoreFault with (prefix := []) (fault := addr) (width := chunk)
      (value := mmio_store_word chunk (le_bytes_to_word64 (word_to_le_bytes chunk (read_xreg h rs2))))
      (tval := addr) (after_store := sys).
    + exact Hsource.
    + constructor.
    + exact Hmmio.
    + reflexivity.
    + now rewrite Hexit.
    + exact Hclock.
  - destruct (scalar_exact_board_clint_narrow_split_store_pmp_fault_from_matched_fetch addr w chunk denied initial_ram disk sectors
      sys h s (input_step_no i) imm rs1 rs2 tlb ic fetch_txns fetched t_fetch
      waiting final final_mem trace cause address Hboundary Hwait Hmatching Hscope Hidx Haddr Hmachine Hbefore Hdenied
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

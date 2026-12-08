(** * MMIO fault replay for misaligned compressed CLINT loads *)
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNarrowWindowRound
  ScalarAccessBoardExactPmaClintSplitWindowSource ScalarAccessBoardExactPmaCompressedClintNarrowSplitFirstPmpLoadRound
  ScalarAccessBoardExactPmaCompressedClintSplitWindowStoreRound.

From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaCompressedClintSplitWindowLoadRound
  ScalarAccessBoardExactPmaMmioTraceReplay.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaCompressedClintW8FirstPmpLoadRound
  ScalarAccessBoardExactPmaCompressedClintW8FirstPmpStoreRound
  ScalarAccessBoardExactPmaClintW8LoadCasesSource
  ScalarAccessBoardExactPmaCompressedClintW8FirstWordFaultLoadRound
  ScalarAccessBoardExactPmaClintW8PlusFourLoadSource
  ScalarAccessBoardExactPmaCompressedClintW8PlusFourLoadRound
  ScalarAccessBoardExactPmaCompressedClintW8SecondPmpLoadRound
  ScalarAccessBoardExactPmaClintWindowWidthCases.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_compressed_clint_window_misaligned_load_fault_cases_route addr h (half : word16) : Prop :=
  let encoding := rvc_ordinary_load_encoding half in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  rvc_ordinary_load_bits half /\
  scalar_clint_window addr (width_bytes_Z (rvc_load_width encoding)) /\
  is_aligned addr (rvc_load_width encoding) = false /\
  bv_add (read_xreg h (rvc_load_base encoding)) (sext64 (rvc_load_offset encoding)) = addr /\
  eff = PrivM.

Definition scalar_exact_board_observed_compressed_clint_window_misaligned_load_fault_cases_input `{FloatOps} initial_ram disk sectors addr i s mem : Prop :=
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
        scalar_exact_board_compressed_clint_window_misaligned_load_fault_cases_route addr h half.

Theorem scalar_exact_board_observed_compressed_clint_window_misaligned_load_fault_cases_mmio_matcher
    `{FloatOps} initial_ram disk sectors addr :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_clint_window_misaligned_load_fault_cases_input initial_ram disk sectors addr).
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
  destruct (Hroute half Hbits) as (Hform & Hfull_range & Hunaligned & Haddr & Hmachine).
  destruct (scalar_clint_window_misaligned_split_cases addr
    (rvc_load_width (rvc_ordinary_load_encoding half)) Hfull_range Hunaligned)
    as [(chunk & Hscope) | (Hwidth & Hrange & Hchunk)].
  - destruct (pmp_check (csr_pmp (hart_csr h))
      (effective_priv (hart_csr h) (hart_priv h) AccLoad) addr chunk AccLoad) eqn:Hperm.
    + destruct (scalar_exact_board_compressed_clint_split_window_load_fault_from_matched_fetch
        initial_ram disk sectors addr chunk sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
        waiting final final_mem trace cause address Hboundary Hwait Hform Hscope Hmatching Haddr Hmachine Hperm
        Hrun Hobserve) as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
      set (txn := scalar_clint_window_load_fault_txn addr chunk).
      do 2 eexists.
      exists (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
        (fetch_txns ++ [txn])).
      split; [exact Hmemory|]. split; [exact Hnext|].
      eapply ScalarMmioTraceLoadFault
        with (prefix := []) (fault := addr) (width := chunk).
      * exact Hsource.
      * constructor.
      * exact Hmmio.
      * reflexivity.
      * now rewrite Hexit.
      * exact Hclock.
    + destruct (scalar_exact_board_compressed_clint_narrow_split_load_first_pmp_fault_from_matched_fetch
        initial_ram disk sectors addr chunk sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
        waiting final final_mem trace cause address Hboundary Hwait Hform Hscope Hmatching Haddr Hmachine Hperm
        Hrun Hobserve) as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
      do 2 eexists.
      exists (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
        (fetch_txns ++ [])).
      split; [exact Hmemory|]. split; [exact Hnext|].
      eapply ScalarMmioTraceReadPrefixFault
        with (prefix := []) (fault := addr).
      * exact Hsource.
      * constructor.
      * exact Hmmio.
      * reflexivity.
      * now rewrite Hexit.
      * exact Hclock.
  - destruct (scalar_clint_w8_word_split_load_cases addr (hart_csr h)
      (effective_priv (hart_csr h) (hart_priv h) AccLoad) Hrange Hchunk)
      as [Hdeny | [(Hfirst & Hdecode_first) | [(timer & -> & Hfirst & Hsecond) |
        (timer & -> & Hfirst & Hsecond)]]].
    + destruct (scalar_exact_board_compressed_clint_w8_load_first_pmp_fault_from_matched_fetch
        initial_ram disk sectors addr sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
        waiting final final_mem trace cause address Hboundary Hwait Hform Hwidth Hrange Hchunk Hmatching Haddr Hmachine Hdeny
        Hrun Hobserve) as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
      do 2 eexists.
      exists (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
        (fetch_txns ++ [])).
      split; [exact Hmemory|]. split; [exact Hnext|].
      eapply ScalarMmioTraceReadPrefixFault with (prefix := []) (fault := addr).
      * exact Hsource.
      * constructor.
      * exact Hmmio.
      * reflexivity.
      * now rewrite Hexit.
      * exact Hclock.
    + destruct (scalar_exact_board_compressed_clint_w8_first_word_load_fault_from_matched_fetch
        initial_ram disk sectors addr sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
        waiting final final_mem trace cause address Hboundary Hwait Hform Hwidth Hdecode_first Hmatching Haddr Hmachine Hfirst
        Hrun Hobserve) as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
      set (txn := scalar_clint_window_load_fault_txn addr W4).
      do 2 eexists.
      exists (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
        (fetch_txns ++ [txn])).
      split; [exact Hmemory|]. split; [exact Hnext|].
      eapply ScalarMmioTraceLoadFault with (prefix := []) (fault := addr) (width := W4).
      * exact Hsource.
      * constructor.
      * exact Hmmio.
      * reflexivity.
      * now rewrite Hexit.
      * exact Hclock.
    + destruct (scalar_exact_board_compressed_clint_w8_load_second_pmp_fault_from_matched_fetch
        initial_ram disk sectors timer sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
        waiting final final_mem trace cause address Hboundary Hwait Hform Hwidth Hmatching Haddr Hmachine Hfirst Hsecond
        Hrun Hobserve) as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
      set (fault := bv_add_Z (scalar_clint_w8_plus_four_load_addr (Some timer)) 4).
      set (txn := scalar_clint_word_load_txn (scalar_clint_w8_timer_high_word timer) (sys_clint sys)).
      do 2 eexists.
      exists (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) fault)
        (fetch_txns ++ [txn])).
      split; [exact Hmemory|]. split; [exact Hnext|].
      eapply ScalarMmioTraceReadPrefixFault with (prefix := [txn]) (fault := fault).
      * exact Hsource.
      * constructor; [exact I|constructor].
      * exact Hmmio.
      * reflexivity.
      * now rewrite Hexit.
      * exact Hclock.
    + destruct (scalar_exact_board_compressed_clint_w8_plus_four_load_fault_from_matched_fetch
        initial_ram disk sectors (Some timer) sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
        waiting final final_mem trace cause address Hboundary Hwait Hform Hwidth Hmatching Haddr Hmachine Hfirst Hsecond
        Hrun Hobserve) as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
      set (fault := bv_add_Z (scalar_clint_w8_plus_four_load_addr (Some timer)) 4).
      set (txn := scalar_clint_word_load_txn (scalar_clint_w8_timer_high_word timer) (sys_clint sys)).
      set (txns := scalar_clint_w8_plus_four_load_txns (Some timer) (sys_clint sys)).
      do 2 eexists.
      exists (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) fault)
        (fetch_txns ++ txns)).
      split; [exact Hmemory|]. split; [exact Hnext|].
      eapply ScalarMmioTraceLoadFault with (prefix := [txn]) (fault := fault) (width := W4).
      * exact Hsource.
      * constructor; [exact I|constructor].
      * exact Hmmio.
      * reflexivity.
      * now rewrite Hexit.
      * exact Hclock.
Qed.

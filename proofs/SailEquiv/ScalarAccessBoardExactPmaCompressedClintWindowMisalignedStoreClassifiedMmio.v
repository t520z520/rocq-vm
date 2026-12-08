(** * MMIO fault replay for misaligned compressed CLINT stores *)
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

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintW8FirstPmpSource
  ScalarAccessBoardExactPmaCompressedClintW8FirstPmpStoreRound
  ScalarAccessBoardExactPmaCompressedClintW8SecondPmpWindowStoreRound
  ScalarAccessBoardExactPmaCompressedClintW8FirstWordFaultStoreRound
  ScalarAccessBoardExactPmaClintW8WordSplitRoute
  ScalarAccessBoardExactPmaClintW8PlusFourLoadSource
  ScalarAccessBoardExactPmaClintW8PlusFourStoreSource
  ScalarAccessBoardExactPmaClintW8PlusFourStoreRound
  ScalarAccessBoardExactPmaCompressedClintW8PlusFourStoreRound
  ScalarAccessBoardExactPmaClintWindowWidthCases.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_compressed_clint_window_misaligned_store_fault_cases_route (addr : paddr) h (half : word16) : Prop :=
  let encoding := rvc_ordinary_store_encoding half in
  rvc_ordinary_store_bits half /\
  scalar_clint_window addr (width_bytes_Z (rvc_store_width encoding)) /\
  is_aligned addr (rvc_store_width encoding) = false /\
  bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding)) = addr /\
  effective_priv (hart_csr h) (hart_priv h) AccStore = PrivM.

Definition scalar_exact_board_observed_compressed_clint_window_misaligned_store_fault_cases_input `{FloatOps} initial_ram disk sectors (addr : paddr) i s mem : Prop :=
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
        scalar_exact_board_compressed_clint_window_misaligned_store_fault_cases_route addr h half.

Theorem scalar_exact_board_observed_compressed_clint_window_misaligned_store_fault_cases_mmio_matcher
    `{FloatOps} initial_ram disk sectors addr :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_clint_window_misaligned_store_fault_cases_input initial_ram disk sectors addr).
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
    (rvc_store_width (rvc_ordinary_store_encoding half)) Hfull_range Hunaligned)
    as [(chunk & Hscope) | (Hw & Hwindow & Hwidth)].
  - set (encoding := rvc_ordinary_store_encoding half).
    destruct (scalar_clint_narrow_split_store_pmp_cases addr (rvc_store_width encoding) chunk (hart_csr h)
      (effective_priv (hart_csr h) (hart_priv h) AccStore))
      as [Hall | (denied & Hidx & Hdenied & Hbefore)].
    + destruct (scalar_exact_board_compressed_clint_split_window_store_fault_from_matched_fetch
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
      * exact Hsource.
      * constructor.
      * exact Hmmio.
      * reflexivity.
      * now rewrite Hexit.
      * exact Hclock.
    + destruct (scalar_exact_board_compressed_clint_narrow_split_store_pmp_fault_from_matched_fetch
        initial_ram disk sectors addr chunk denied sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
        waiting final final_mem trace cause address Hboundary Hwait Hform Hmatching Hscope Hidx Haddr Hmachine Hbefore Hdenied
        Hrun Hobserve) as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
      set (fault := bv_add_Z addr (Z.of_nat denied * width_bytes_Z chunk)).
      do 2 eexists.
      exists (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) fault) fetch_txns).
      split; [exact Hmemory|]. split; [exact Hnext|].
      eapply ScalarMmioTraceNoDeviceStoreFault with (fault := fault).
      * exact Hsource.
      * exact Hmmio.
      * reflexivity.
      * now rewrite Hexit.
      * exact Hclock.
  - set (encoding := rvc_ordinary_store_encoding half).
    set (cs := hart_csr h).
    set (eff := effective_priv cs (hart_priv h) AccStore).
    destruct (pmp_check (csr_pmp cs) eff addr W4 AccStore) eqn:Hfirst.
    + destruct (pmp_check (csr_pmp cs) eff (bv_add_Z addr 4) W4 AccStore) eqn:Hsecond.
      * destruct (scalar_clint_w8_word_split_route addr Hwindow Hwidth)
          as (_ & [(timer & Htimer & _) | (Hscope & _)]).
        -- rewrite Htimer in Haddr, Hfirst, Hsecond.
          destruct (scalar_exact_board_compressed_clint_w8_plus_four_store_fault_from_matched_fetch
            initial_ram disk sectors (Some timer) sys h s (input_step_no i) half
            tlb ic fetch_txns fetched t_fetch waiting final final_mem trace cause address
            Hboundary Hwait Hform Hw Hmatching Haddr Hmachine Hfirst Hsecond Hrun Hobserve)
            as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
          set (source := read_xreg h (rvc_store_data_register encoding)).
          set (target := Some timer).
          set (fault := scalar_clint_w8_plus_four_fault_addr target).
          set (txns := scalar_clint_w8_plus_four_store_txns target source).
          set (written := scalar_clint_w8_plus_four_store_sys target sys source).
          set (prefix := scalar_clint_w8_plus_four_store_prefix target source).
          set (payload := scalar_clint_w8_plus_four_store_fault_payload target source).
          set (observation := mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) fault)
            (fetch_txns ++ txns)).
          do 2 eexists. exists observation.
          split; [exact Hmemory|]. split; [exact Hnext|].
          eapply ScalarMmioTraceStoreFault with (prefix := prefix) (fault := fault) (width := W4)
            (value := payload) (tval := fault) (after_store := written).
          ++ exact Hsource.
          ++ unfold prefix, target, scalar_clint_w8_plus_four_store_prefix.
             constructor; [exact I|constructor].
          ++ change (board_mmio_trace board (macro_bus_trace observation) =
               prefix ++ [(BusStore fault W4 payload, BusFault)]).
             change (board_mmio_trace board (macro_bus_trace observation) = board_mmio_trace board txns) in Hmmio.
             rewrite Hmmio. exact (scalar_clint_w8_plus_four_store_mmio_projection target source).
          ++ reflexivity.
          ++ now rewrite Hexit.
          ++ exact Hclock.
        -- destruct (scalar_exact_board_compressed_clint_w8_first_word_store_fault_from_matched_fetch
            initial_ram disk sectors addr sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
            waiting final final_mem trace cause address Hboundary Hwait Hform Hw Hscope Hmatching Haddr Hmachine Hfirst Hsecond
            Hrun Hobserve) as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
          set (source := read_xreg h (rvc_store_data_register encoding)).
          set (txn := scalar_clint_window_store_fault_txn addr W4 source).
          set (payload := mmio_store_word W4 (le_bytes_to_word64 (word_to_le_bytes W4 source))).
          do 2 eexists.
          exists (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) addr)
            (fetch_txns ++ [txn])).
          split; [exact Hmemory|]. split; [exact Hnext|].
          eapply ScalarMmioTraceStoreFault with (prefix := []) (fault := addr) (width := W4)
            (value := payload) (tval := addr) (after_store := sys).
          ++ exact Hsource.
          ++ constructor.
          ++ exact Hmmio.
          ++ reflexivity.
          ++ now rewrite Hexit.
          ++ exact Hclock.
      * pose proof (ScalarAccessBoardExactPmaClintW8FirstPmpSource.scalar_clint_w8_word_split_unaligned
          addr Hwidth) as Halign.
        destruct (scalar_exact_board_compressed_clint_w8_window_store_second_pmp_fault_from_matched_fetch
          initial_ram disk sectors addr sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
          waiting final final_mem trace cause address Hboundary Hwait Hform Hw Hmatching Hwindow Halign Hwidth
          Haddr Hmachine Hfirst Hsecond Hrun Hobserve)
          as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
        set (fault := bv_add_Z addr 4).
        do 2 eexists.
        exists (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) fault) fetch_txns).
        split; [exact Hmemory|]. split; [exact Hnext|].
        eapply ScalarMmioTraceNoDeviceStoreFault with (fault := fault).
        -- exact Hsource.
        -- exact Hmmio.
        -- reflexivity.
        -- now rewrite Hexit.
        -- exact Hclock.
    + destruct (scalar_exact_board_compressed_clint_w8_store_first_pmp_fault_from_matched_fetch
        initial_ram disk sectors addr sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
        waiting final final_mem trace cause address Hboundary Hwait Hform Hw Hwindow Hwidth Hmatching
        Haddr Hmachine Hfirst Hrun Hobserve)
        as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
      do 2 eexists.
      exists (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) addr) (fetch_txns ++ [])).
      split; [exact Hmemory|]. split; [exact Hnext|].
      eapply ScalarMmioTraceNoDeviceStoreFault with (fault := addr).
      * exact Hsource.
      * exact Hmmio.
      * reflexivity.
      * now rewrite Hexit.
      * exact Hclock.
Qed.

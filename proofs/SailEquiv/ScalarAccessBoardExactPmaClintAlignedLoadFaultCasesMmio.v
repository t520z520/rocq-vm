(** * Classified ordered MMIO replay for aligned CLINT load faults *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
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
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNarrowWindowRound
  ScalarAccessBoardExactPmaClintSplitWindowSource ScalarAccessBoardExactPmaClintAlignedLoadPmpRound.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintAlignedLoadPmpFault.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessAlignedSource ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaClintNarrowWindowVirtual
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintAlignedLoadDeviceVirtual
  ScalarAccessBoardExactPmaClintAlignedLoadDeviceRound.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_clint_aligned_load_fault_cases_input `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc addr w signed rd rs delta,
      let raw := ST.instr_info_instbits info in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccLoad in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = false /\
      bv_extract 0 7 raw = Z_to_bv 7 0x03 /\
      decode32 raw = Some (I_Load w signed rd rs delta) /\
      scalar_clint_aligned_load_window addr w /\
      bv_add (read_xreg h rs) delta = addr /\
      eff = PrivM /\
      (pmp_check (csr_pmp cs) eff addr w AccLoad = false \/
        scalar_clint_native_register_rejected addr w).

Theorem scalar_exact_board_observed_clint_aligned_load_fault_cases_mmio_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_clint_aligned_load_fault_cases_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & fault_priv & context & fault_pc & addr & w & signed & rd & rs & delta &
      Htyped & Hcompressed & Hop & Hdecode & Hscope & Haddr & Hmachine & Hfault_case).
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
  destruct (scalar_load_raw_decode raw w signed rd rs delta Hop Hdecode) as (imm & Hraw & -> & Hwidth).
  rewrite Hraw in Hmatching.
  destruct (pmp_check (csr_pmp (hart_csr h)) (effective_priv (hart_csr h) (hart_priv h) AccLoad)
    addr w AccLoad) eqn:Hallow.
  - destruct Hfault_case as [Hbad | Hdecode_rejected]; [discriminate|].
    destruct Hscope as (Halign & Hrange).
    pose proof (ScalarAccessAlignedSource.scalar_aligned_remainder addr w Halign) as Hrem.
    assert (Hround :
      let txn := scalar_clint_window_load_fault_txn addr w in
      let obs := mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
        (fetch_txns ++ [txn]) in
      exists sys1 h1,
        board_mmio_trace board (macro_bus_trace obs) = [txn] /\
        hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
          (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0)) h sys obs h1 sys /\
        sail_macro_observes_hart_outcome handle (input_step_no i) false s (board_memory sys)
          waiting trace (macro_boundary_outcome obs) /\
        final_mem = board_memory sys1 /\
        scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys1 h1 final /\
        scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys1 h1 final).
    { set (htrap := apply_trap (set_icache (set_tlb h tlb) ic) false
        (exception_code ExcLoadAccessFault) addr).
      exists (scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))), htrap.
      assert (Hwidths : (w = W1 \/ w = W2) \/ (w = W4 \/ w = W8)) by (destruct w; auto).
      destruct Hwidths as [Hnarrow | Hwide].
      - assert (Hscope : scalar_clint_narrow_window_access addr w).
        { exact (conj Hnarrow (conj Hrange Hrem)). }
        exact (scalar_exact_board_clint_narrow_window_load_fault_from_matched_fetch
          addr initial_ram disk sectors sys h s (input_step_no i) w signed imm rs rd tlb ic fetch_txns fetched t_fetch
          waiting final final_mem trace cause address Hboundary Hwait Hmatching Hscope Haddr Hmachine Hallow
          Hrun Hobserve).
      - assert (Hscope : scalar_clint_aligned_wide_load_device_scope addr w).
        { exact (conj Hwide (conj Hrange (conj Hrem Hdecode_rejected))). }
        exact (scalar_exact_board_clint_aligned_load_device_fault_from_matched_fetch
          addr initial_ram disk sectors sys h s (input_step_no i) w signed imm rs rd tlb ic fetch_txns fetched t_fetch
          waiting final final_mem trace cause address Hboundary Hwait Hmatching Hwidth Hscope Haddr Hmachine Hallow
          Hrun Hobserve). }
    destruct Hround as (sys1 & h1 & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
    set (txn := scalar_clint_window_load_fault_txn addr w).
    do 2 eexists.
    exists (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
      (fetch_txns ++ [txn])).
    split; [exact Hmemory|]. split; [exact Hnext|].
    eapply ScalarMmioTraceLoadFault with (prefix := []) (fault := addr) (width := w).
    + exact Hsource.
    + constructor.
    + exact Hmmio.
    + reflexivity.
    + now rewrite Hexit.
    + exact Hclock.
  - destruct (scalar_exact_board_clint_aligned_load_pmp_fault_from_matched_fetch
      addr w initial_ram disk sectors sys h s (input_step_no i) signed imm rs rd tlb ic fetch_txns fetched t_fetch
      waiting final final_mem trace cause address Hboundary Hwait Hmatching Hwidth Hscope Haddr Hmachine Hallow
      Hrun Hobserve) as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
    do 2 eexists.
    exists (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
      (fetch_txns ++ [])).
    split; [exact Hmemory|]. split; [exact Hnext|].
    eapply ScalarMmioTraceReadPrefixFault with (prefix := []) (fault := addr).
    + exact Hsource.
    + constructor.
    + exact Hmmio.
    + reflexivity.
    + now rewrite Hexit.
    + exact Hclock.
Qed.

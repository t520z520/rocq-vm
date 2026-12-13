(** * Typed replay of CLINT faults at the first fragment of split accesses *)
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
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNarrowWindowRound
  ScalarAccessBoardExactPmaClintSplitWindowSource ScalarAccessBoardExactPmaClintSplitWindowRound.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_clint_split_window_load_fault_input `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc addr w chunk signed rd rs delta,
      let raw := ST.instr_info_instbits info in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccLoad in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = false /\
      bv_extract 0 7 raw = Z_to_bv 7 0x03 /\
      decode32 raw = Some (I_Load w signed rd rs delta) /\
      scalar_clint_window_narrow_split addr w chunk /\
      bv_add (read_xreg h rs) delta = addr /\
      eff = PrivM /\
      pmp_check (csr_pmp cs) eff addr chunk AccLoad = true.

Theorem scalar_exact_board_observed_clint_split_window_load_fault_round `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_clint_split_window_load_fault_input initial_ram disk sectors i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists addr w chunk fetch_txns sys' h',
    let txn := scalar_clint_window_load_fault_txn addr chunk in
    let obs := mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
      (fetch_txns ++ [txn]) in
    scalar_clint_window_narrow_split addr w chunk /\
    board_mmio_trace board (macro_bus_trace obs) = [txn] /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0)) h sys obs h' sys /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i) s (board_memory sys)
      waiting trace (macro_boundary_outcome obs) /\
    final_mem = board_memory sys' /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final.
Proof.
  intros Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & fault_priv & context & fault_pc & addr & w & chunk & signed & rd & rs & delta &
      Htyped & Hcompressed & Hop & Hdecode & Hscope & Haddr & Hmachine & Hallow).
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
  destruct (scalar_exact_board_clint_split_window_load_fault_from_matched_fetch addr w chunk initial_ram disk sectors
    sys h s (input_step_no i) signed imm rs rd tlb ic fetch_txns fetched t_fetch
    waiting final final_mem trace cause address Hboundary Hwait Hmatching Hwidth Hscope Haddr Hmachine Hallow
    Hrun Hobserve) as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  exists addr, w, chunk, fetch_txns. do 2 eexists.
  split; [exact Hscope|]. split; [exact Hmmio|]. split; [exact Hsource|].
  split; [now rewrite Hexit|]. exact (conj Hmemory (conj Hclock Hnext)).
Qed.


Definition scalar_exact_board_observed_clint_split_window_store_fault_input `{FloatOps} initial_ram disk sectors i s mem : Prop :=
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
      eff = PrivM /\
      (forall offset, 0 <= offset < Z.of_nat (scalar_clint_window_split_count w chunk) ->
        pmp_check (csr_pmp cs) eff (bv_add_Z addr (offset * width_bytes_Z chunk)) chunk AccStore = true).

Theorem scalar_exact_board_observed_clint_split_window_store_fault_round `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_clint_split_window_store_fault_input initial_ram disk sectors i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists addr w chunk rs2 fetch_txns sys' h',
    let txn := scalar_clint_window_store_fault_txn addr chunk (read_xreg h rs2) in
    let device_txn := scalar_clint_window_store_mmio_fault_txn addr chunk (read_xreg h rs2) in
    let obs := mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) addr)
      (fetch_txns ++ [txn]) in
    scalar_clint_window_narrow_split addr w chunk /\
    board_mmio_trace board (macro_bus_trace obs) = [device_txn] /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0)) h sys obs h' sys /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i) s (board_memory sys)
      waiting trace (macro_boundary_outcome obs) /\
    final_mem = board_memory sys' /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final.
Proof.
  intros Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & fault_priv & context & fault_pc & addr & w & chunk & rs1 & rs2 & delta &
      Htyped & Hcompressed & Hop & Hdecode & Hscope & Haddr & Hmachine & Hallow).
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
  destruct (scalar_exact_board_clint_split_window_store_fault_from_matched_fetch addr w chunk initial_ram disk sectors
    sys h s (input_step_no i) imm rs1 rs2 tlb ic fetch_txns fetched t_fetch
    waiting final final_mem trace cause address Hboundary Hwait Hmatching Hscope Haddr Hmachine Hallow
    Hrun Hobserve) as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  exists addr, w, chunk, rs2, fetch_txns. do 2 eexists.
  split; [exact Hscope|]. split; [exact Hmmio|]. split; [exact Hsource|].
  split; [now rewrite Hexit|]. exact (conj Hmemory (conj Hclock Hnext)).
Qed.



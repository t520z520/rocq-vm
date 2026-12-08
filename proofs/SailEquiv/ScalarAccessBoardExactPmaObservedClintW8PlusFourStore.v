(** * Recover a clocked CLINT doubleword STORE after an optional word commit from its typed trap observation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  BoardMmioTrace ScalarAccessStoreRawDecode ScalarAccessSourceBoardMacro
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessActiveFetchInstructionBits ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintWordPlusTwoStoreSource ScalarAccessBoardExactPmaClintWordPlusTwoLoadFault
  ScalarAccessBoardExactPmaClintWordMisalignedLoadData ScalarAccessBoardExactPmaClintW8PlusFourLoadSource
  ScalarAccessBoardExactPmaClintW8PlusFourStoreSource ScalarAccessBoardExactPmaClintW8PlusFourStoreRound
  ScalarAccessBoardExactPmaClintWordPlusTwoStoreRound.

From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_clint_w8_plus_four_store_fault_input `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc target rs1 rs2 delta,
      let raw := ST.instr_info_instbits info in
      let addr := scalar_clint_w8_plus_four_load_addr target in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccStore in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = false /\
      bv_extract 0 7 raw = Z_to_bv 7 0x23 /\
      decode32 raw = Some (I_Store W8 rs1 rs2 delta) /\
      bv_add (read_xreg h rs1) delta = addr /\
      eff = PrivM /\
      pmp_check (csr_pmp cs) eff addr W4 AccStore = true /\
      pmp_check (csr_pmp cs) eff (bv_add_Z addr 4) W4 AccStore = true.

Theorem scalar_exact_board_observed_clint_w8_plus_four_store_fault_round `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_clint_w8_plus_four_store_fault_input initial_ram disk sectors i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists target rs2 fetch_txns sys' h',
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
    as (info & fault_priv & context & fault_pc & target & rs1 & rs2 & delta &
      Htyped & Hcompressed & Hop & Hdecode & Haddr & Hmachine & Hallowed & Hafter).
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
  destruct (scalar_store_raw_decode raw W8 rs1 rs2 delta Hop Hdecode) as (imm & Hraw & ->).
  rewrite Hraw in Hmatching.
  destruct (scalar_exact_board_clint_w8_plus_four_store_fault_from_matched_fetch target initial_ram disk sectors
    sys h s (input_step_no i) imm rs1 rs2 tlb ic fetch_txns fetched t_fetch
    waiting final final_mem trace cause address Hboundary Hwait Hmatching Haddr Hmachine Hallowed Hafter
    Hrun Hobserve) as (Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  exists target, rs2, fetch_txns. do 2 eexists.
  split; [exact Hmmio|]. split; [exact Hsource|].
  split; [now rewrite Hexit|]. exact (conj Hmemory (conj Hclock Hnext)).
Qed.


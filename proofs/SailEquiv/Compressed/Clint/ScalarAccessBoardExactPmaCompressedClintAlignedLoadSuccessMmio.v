(** * Select the successful native CLINT register for observed compressed loads *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaRetiredFetchWitness ScalarAccessRvcOrdinaryLoadDecode
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPmaClintAlignedLoadRegister
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaClintAlignedLoadPmpFault
  ScalarAccessBoardExactPmaCompressedClintWideLoadData
  ScalarAccessBoardExactPmaCompressedClintWordLoadRetirement
  ScalarAccessBoardExactPmaCompressedTimerLoadRetirement
  ScalarAccessBoardExactPmaTimerOutcome ScalarAccessBoardExactPmaDataOutcomeSchedule
  ScalarAccessBoardExactPmaMmioTraceReplay.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_compressed_clint_aligned_load_success_route h (half : word16) : Prop :=
  let encoding := rvc_ordinary_load_encoding half in
  let w := rvc_load_width encoding in
  let addr := bv_add (read_xreg h (rvc_load_base encoding)) (sext64 (rvc_load_offset encoding)) in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  rvc_ordinary_load_bits half /\
  scalar_clint_aligned_load_window addr w /\
  ~ scalar_clint_native_register_rejected addr w /\
  eff = PrivM /\
  pmp_check (csr_pmp cs) eff addr w AccLoad = true.

Definition scalar_exact_board_observed_compressed_clint_aligned_load_success_input `{FloatOps}
    initial_ram disk sectors i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s mem waiting trace HRetired /\
    forall info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) ->
      ST.instr_info_compressed info = true /\
      forall half, ST.instr_info_instbits info = bv_zero_extend 32 half ->
        scalar_exact_board_compressed_clint_aligned_load_success_route h half.

Theorem scalar_exact_board_observed_compressed_clint_aligned_load_success_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_timer_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_clint_aligned_load_success_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun) as (Hretired & Hpolicy).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  pose proof Hretired as Hretired_fixed.
  rewrite Hexit in Hretired_fixed, Hpolicy.
  destruct (scalar_exact_board_reachable_observed_retirement_fetch_bits
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    (proj1 Hboundary) Hfixed Hretired_fixed)
    as (_ & info & fetch_txns & tlb & ic & fetched & t_fetch & Htyped & _ & Horigin).
  destruct (Hpolicy info Htyped) as (Hcompressed & Hroute).
  destruct Horigin as [(raw & Hbase & _ & _) | (half & _ & Hbits & Hmatch)];
    [congruence|].
  destruct (Hroute half Hbits) as (Hform & (_ & Hwindow) & Hregister & Hmachine & Hallowed).
  set (encoding := rvc_ordinary_load_encoding half) in *.
  set (addr := bv_add (read_xreg h (rvc_load_base encoding)) (sext64 (rvc_load_offset encoding))) in *.
  remember (rvc_load_width encoding) as w eqn:Hw in Hwindow, Hregister, Hallowed.
  pose proof (scalar_clint_native_load_target_of_decoder addr w Hwindow Hregister) as Htarget.
  destruct w; cbn [scalar_clint_native_load_target] in Htarget; try contradiction.
  - destruct Htarget as (target & Haddr).
    rewrite Haddr in Hallowed.
    destruct (scalar_exact_board_compressed_w4_clint_load_retires_from_matched_fetch
      target initial_ram disk sectors sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
      waiting final final_mem trace Hboundary Hform (eq_sym Hw) Hmatch Haddr Hmachine Hallowed Hfixed
      Hretired_fixed) as (_ & Hprojection & Hsource & _ & _ & _ & _ & Hmemory & Hclock & Hnext & _).
    set (bytes := word_to_le_bytes W4 (zext64 (scalar_clint_word_value target (sys_clint sys)))).
    set (retired := retire_to (write_xreg (set_icache (set_tlb h tlb) ic)
      (rvc_load_destination encoding) (le_bytes_to_sext64 W4 bytes)) (bv_add_Z (hart_pc h) 2)).
    set (txn := scalar_clint_word_load_txn target (sys_clint sys)).
    exists sys, (scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys))), retired,
      (mkHartMacroObservation HRetired (fetch_txns ++ [txn])), txn.
    split; [exact Hmemory|].
    constructor.
    + exact Hsource.
    + apply ScalarExactBoardClintWordRead.
    + exact Hprojection.
    + reflexivity.
    + exact Hretired.
    + exact Hclock.
    + exact Hnext.
  - destruct Htarget as (target & Haddr).
    rewrite Haddr in Hallowed.
    destruct (scalar_exact_board_compressed_w8_clint_load_retires_from_matched_fetch
      target initial_ram disk sectors sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
      waiting final final_mem trace Hboundary Hform (eq_sym Hw) Hmatch Haddr Hmachine Hallowed Hfixed
      Hretired_fixed) as (_ & Hprojection & Hsource & _ & _ & _ & _ & Hmemory & Hclock & Hnext & _).
    set (bytes := word_to_le_bytes W8 (scalar_board_clint_w8_load_value target (sys_clint sys))).
    set (retired := retire_to (write_xreg (set_icache (set_tlb h tlb) ic)
      (rvc_load_destination encoding) (le_bytes_to_sext64 W8 bytes)) (bv_add_Z (hart_pc h) 2)).
    set (txn := scalar_board_clint_w8_load_txn target (sys_clint sys)).
    exists sys, (scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys))), retired,
      (mkHartMacroObservation HRetired (fetch_txns ++ [txn])), txn.
    split; [exact Hmemory|].
    constructor.
    + exact Hsource.
    + destruct target; [apply ScalarExactBoardTimerRead|apply ScalarExactBoardClintMsipWideRead].
    + exact Hprojection.
    + reflexivity.
    + exact Hretired.
    + exact Hclock.
    + exact Hnext.
Qed.

Theorem scalar_exact_board_observed_compressed_clint_aligned_load_success_mmio_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_clint_aligned_load_success_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hinput Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_aligned_load_success_outcome_matcher
    initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hinput Hrun)
    as (sys_data & sys' & h' & observation & txn & Hmemory & Hround).
  exists sys', h', observation. split; [exact Hmemory|].
  split; [now destruct Hround|].
  eapply ScalarMmioTraceFromDataRound with (device := Some txn).
  eapply ScalarDataOutcomeTimer with (sys_data := sys_data). exact Hround.
Qed.

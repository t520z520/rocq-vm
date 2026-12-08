(** * Replay a successful native CLINT store selected by the observed address *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode FloatOps Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  ScalarAccessExecuteStore ScalarAccessBoardMsipRoute ClintEquiv_TimerW4Store
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintNativeStoreRoute ScalarAccessBoardExactPmaTimerLoad
  ScalarAccessBoardExactPmaTimerStore ScalarAccessBoardExactPmaObservedTimerStore
  ScalarAccessBoardExactPmaMtimeStore ScalarAccessBoardExactPmaObservedMtimeStore
  ScalarAccessBoardExactPmaMsipStore ScalarAccessBoardExactPmaObservedMsipStore
  ScalarAccessBoardExactPmaMsipWordStoreRound ScalarAccessBoardExactPmaObservedMsipWordStore
  ScalarAccessBoardExactPmaClintWordStore ScalarAccessBoardExactPmaObservedClintWordStore
  ScalarAccessBoardExactPmaTimerOutcome ScalarAccessBoardExactPmaDataOutcomeSchedule
  ScalarAccessBoardExactPmaMmioTraceReplay.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_observed_clint_native_store_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info w rs1 rs2 delta addr native,
      let raw := ST.instr_info_instbits info in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccStore in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      bv_extract 0 7 raw = Z_to_bv 7 0x23 /\
      decode32 raw = Some (I_Store w rs1 rs2 delta) /\
      bv_add (read_xreg h rs1) delta = addr /\
      eff = PrivM /\
      pmp_check (csr_pmp cs) eff addr w AccStore = true /\
      scalar_clint_window addr (width_bytes_Z w) /\
      sail_clint_register_width 0xC0000 (bv_unsigned addr - 0x02000000) w = Some native.

Theorem scalar_exact_board_observed_clint_native_store_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_clint_native_store_input.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & w & rs1 & rs2 & delta & addr & native & Htyped & Hcompressed & Hop & Hdecode &
      Hva & Hmachine & Hallowed & Hwindow & Hregister).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  assert (Hretired : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome. rewrite Hactive.
    eexists. exact (conj Htyped eq_refl). }
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  assert (Hactual : sail_macro_observation handle (input_step_no i) false
      (ST.register_lookup SailPostlude.sail_hart_state_reg s) s (board_memory sys) waiting trace
      (observe_sail_macro_outcome (ST.register_lookup SailPostlude.sail_hart_state_reg s) false waiting
        (ST.Step_Execute (ST.Retire_Success tt, info)))) by now rewrite Hactive.
  destruct (scalar_clint_native_store_route_from_register addr w native Hwindow Hregister)
    as [[-> [Haddr | (compare & high & Haddr)]] | [-> [Haddr | (timer & Haddr)]]];
    rewrite Haddr in Hva, Hallowed.
  4: destruct timer.
  - destruct (scalar_exact_board_reachable_observed_msip0_word_store_round
      initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
      info rs1 rs2 delta Hboundary Hrun Hretired Hactual Hcompressed Hop Hdecode Hva Hmachine Hallowed)
      as (_ & fetch_txns & tlb & ic & Hmmio & Hsource & Hclock & _ & _ & Hnext & Hmem & _ & _).
    pose proof (ScalarExactBoardClintSoftwareWordWrite sys (scalar_store_payload W4 (read_xreg h rs2))) as Heffect.
    do 5 eexists. split; [exact Hmem|]. constructor;
      [exact Hsource | exact Heffect | exact Hmmio | reflexivity | now rewrite Hexit | exact Hclock | exact Hnext].
  - destruct (scalar_exact_board_reachable_observed_clint_timer_word_store_round
      initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
      info rs1 rs2 delta compare high Hboundary Hrun Hretired Hactual Hcompressed Hop Hdecode Hva Hmachine Hallowed)
      as (_ & fetch_txns & tlb & ic & Hmmio & Hsource & Hclock & _ & _ & Hnext & Hmem & _ & _).
    pose proof (ScalarExactBoardClintTimerWordWrite sys compare high (scalar_store_payload W4 (read_xreg h rs2))) as Heffect.
    do 5 eexists. split; [exact Hmem|]. constructor;
      [exact Hsource | exact Heffect | exact Hmmio | reflexivity | now rewrite Hexit | exact Hclock | exact Hnext].
  - destruct (scalar_exact_board_reachable_observed_msip0_store_round
      initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
      info rs1 rs2 delta Hboundary Hrun Hretired Hactual Hcompressed Hop Hdecode Hva Hmachine Hallowed)
      as (_ & fetch_txns & tlb & ic & Hmmio & Hsource & Hclock & _ & _ & Hnext & Hmem & _ & _).
    pose proof (ScalarExactBoardClintSoftwareWrite sys (read_xreg h rs2)) as Heffect.
    do 5 eexists. split; [exact Hmem|]. constructor;
      [exact Hsource | exact Heffect | exact Hmmio | reflexivity | now rewrite Hexit | exact Hclock | exact Hnext].
  - destruct (scalar_exact_board_reachable_observed_mtime_store_round
      initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
      info rs1 rs2 delta Hboundary Hrun Hretired Hactual Hcompressed Hop Hdecode Hva Hmachine Hallowed)
      as (_ & fetch_txns & tlb & ic & Hmmio & Hsource & Hclock & _ & _ & Hnext & Hmem & _ & _).
    pose proof (ScalarExactBoardTimerTimeWrite sys (read_xreg h rs2)) as Heffect.
    do 5 eexists. split; [exact Hmem|]. constructor;
      [exact Hsource | exact Heffect | exact Hmmio | reflexivity | now rewrite Hexit | exact Hclock | exact Hnext].
  - destruct (scalar_exact_board_reachable_observed_mtimecmp0_store_round
      initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
      info rs1 rs2 delta Hboundary Hrun Hretired Hactual Hcompressed Hop Hdecode Hva Hmachine Hallowed)
      as (_ & fetch_txns & tlb & ic & Hmmio & Hsource & Hclock & _ & _ & Hnext & Hmem & _ & _).
    pose proof (ScalarExactBoardTimerCompareWrite sys (read_xreg h rs2)) as Heffect.
    do 5 eexists. split; [exact Hmem|]. constructor;
      [exact Hsource | exact Heffect | exact Hmmio | reflexivity | now rewrite Hexit | exact Hclock | exact Hnext].
Qed.

Theorem scalar_exact_board_observed_clint_native_store_mmio_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    scalar_exact_board_observed_clint_native_store_input.
Proof.
  apply scalar_exact_board_mmio_trace_matcher_from_data.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  destruct (scalar_exact_board_observed_clint_native_store_outcome_matcher
    i sys h s waiting final final_mem trace Hboundary Hadmit Hrun)
    as (sys_data & sys' & h' & observation & txn & Hmem & Hround).
  exists sys', h', observation, (Some txn).
  split; [exact Hmem|]. split; [now destruct Hround|].
  eapply ScalarDataOutcomeTimer; exact Hround.
Qed.

End Replay.

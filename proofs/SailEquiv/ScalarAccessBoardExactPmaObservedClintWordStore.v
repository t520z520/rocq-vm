(** * Replay a retired CLINT timer half STORE from the instruction recorded by Sail *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule BoardMmioTrace
  ScalarAccessStoreRawDecode ScalarAccessExecuteStore ScalarAccessSourceBoardMacro ScalarAccessPointerMask ScalarAccessBoardControls
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaRetiredBaseFetch ScalarAccessBoardExactPmaClintWordStore
  ScalarAccessBoardExactPmaClintWordStoreRound ClintEquiv_TimerW4Store
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMixedPendingInterruptReplay.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_reachable_observed_clint_timer_word_store_round `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info rs1 rs2 delta (compare high : bool) :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let raw := ST.instr_info_instbits info in
  let pa := sail_clint_timer_word_store_pa compare high in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let data := scalar_store_payload W4 (read_xreg h rs2) in
  let sys_written := scalar_source_write_clint_timer_word compare high sys data in
  let txn := scalar_source_clint_timer_word_store_txn compare high data in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
  decode32 raw = Some (I_Store W4 rs1 rs2 delta) ->
  bv_add (read_xreg h rs1) delta = pa ->
  eff = PrivM ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  waiting = false /\
  exists fetch_txns tlb ic,
    let h_read := set_icache (set_tlb h tlb) ic in
    let h' := retire_to (set_sbuf h_read []) (bv_add_Z (hart_pc h) 4) in
    let sys' := scalar_source_board_tick (scalar_source_board h' sys_written (sys_ram sys)) in
    board_mmio_trace board (fetch_txns ++ [txn]) = [txn] /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0))
      h sys (mkHartMacroObservation HRetired (fetch_txns ++ [txn])) h' sys_written /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' final /\
    clint_get_mtimecmp (sys_clint sys') 0 = (if compare
      then sail_clint_timer_word_store_value high (clint_get_mtimecmp (sys_clint sys) 0) data
      else clint_get_mtimecmp (sys_clint sys) 0) /\
    clint_mtime (sys_clint sys') = bv_add_Z (if compare then clint_mtime (sys_clint sys)
      else sail_clint_timer_word_store_value high (clint_mtime (sys_clint sys)) data) 1 /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys' /\
    sys_ram sys' = sys_ram sys /\
    scalar_board_controls_preserved s final.
Proof.
  intros initial raw pa cs eff data sys_written txn Hboundary Hactual Hretired Htyped
    Hcompressed Hop Hdecode Hva Hmachine Hallowed.
  pose proof Hboundary as ((Hreach & Hcoherent & Hrelated) & Hpmm).
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches initial_ram disk sectors
    sys h s step_no waiting final final_mem trace info raw (conj Hreach (conj Hcoherent Hrelated))
    Hactual Hretired Htyped Hcompressed eq_refl)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & _).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final final_mem trace
    Hrelated Hwait Hactual Hretired) as Hnone.
  destruct (scalar_store_raw_decode raw W4 rs1 rs2 delta Hop Hdecode) as (imm & Hraw & ->).
  rewrite Hraw in Hmatching.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hrelated)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _).
  assert (Heff : scalar_pmm_disabled s eff) by now rewrite Hmachine.
  destruct (scalar_exact_board_clint_timer_word_store_from_matched_fetch sys h s step_no
    imm rs1 rs2 tlb ic fetch_txns fetched t_fetch compare high Hrelated Hwait Hnone Hmatching Hcoherent
    Hva Hmachine Hstatus Hpaging Hsatp Heff Hlegal Hallowed)
    as (expected & expected_trace & Hmmio & Hsource & Hrun & _ & Hclock & Hnext & Hcache & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (Hwaiting & Hend & Hmemory & _).
  subst expected.
  split; [exact Hwaiting|].
  exists fetch_txns, tlb, ic.
  split; [exact Hmmio|]. split; [exact Hsource|]. split; [exact Hclock|].
  split.
  { unfold sys_written, scalar_source_write_clint_timer_word, sail_clint_timer_word_store_state.
    destruct compare; [|reflexivity].
    unfold clint_get_mtimecmp.
    cbn [scalar_source_board_tick scalar_source_board clint_tick sys_clint clint_mtimecmp_map].
    now rewrite lookup_insert_eq. }
  split; [destruct compare; reflexivity|]. split; [|exact (conj Hmemory (conj eq_refl Hcontrols))].
  split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)].
  split.
  - destruct Hclock as [[Hschedule _ _] _].
    eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  - exact (conj Hcache Hnext).
Qed.

Definition scalar_exact_board_observed_clint_timer_word_store_input `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info rs1 rs2 delta (compare high : bool),
      let raw := ST.instr_info_instbits info in
      let pa := sail_clint_timer_word_store_pa compare high in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccStore in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      bv_extract 0 7 raw = Z_to_bv 7 0x23 /\
      decode32 raw = Some (I_Store W4 rs1 rs2 delta) /\
      bv_add (read_xreg h rs1) delta = pa /\
      eff = PrivM /\
      pmp_check (csr_pmp cs) eff pa W4 AccStore = true.

Theorem scalar_exact_board_observed_clint_timer_word_store_input_matcher `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_actual_macro_matcher initial_ram disk sectors
    (scalar_exact_board_observed_clint_timer_word_store_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & rs1 & rs2 & delta & compare & high & Htyped & Hcompressed & Hop & Hdecode &
      Hva & Hmachine & Hallowed).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  assert (Hretired : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome.
    change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
    rewrite Hactive.
    exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))).
    exact (conj Htyped eq_refl). }
  destruct (scalar_exact_board_reachable_observed_clint_timer_word_store_round initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info rs1 rs2 delta compare high Hboundary Hrun Hretired
    ltac:(now rewrite Hactive) Hcompressed Hop Hdecode Hva Hmachine Hallowed)
    as (_ & fetch_txns & tlb & ic & _ & _ & [[Hsteps _ _] _] & _ & _ & Hnext & Hmem & _ & _).
  do 2 eexists. exact (conj Hsteps (conj Hnext Hmem)).
Qed.

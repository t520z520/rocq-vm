(** * Observed raw FENCE.I round, parameterized by decode and execute witnesses

    The round composition consumes the actual observed typed retirement and the
    checked source/Sail pair and endpoint seams. It contains no matcher wrappers
    or generated-decode proof closure.
*)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SailRunDeterminism BoundaryOutcomeAgreement HartStateEquiv
  ScalarAccessBoardClockSchedule
  FenceEquiv PCBridge SeqMacroOutcome ScalarAccessBoardInitialBare ScalarAccessBoardControls ScalarAccessBoardExactPmaBoundary ICacheBoundary
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRetiredBaseFetchFocused ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaFencePair ScalarAccessBoardExactPmaFenceEndpoint.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition observed_fence_board := sail_rva20s64_board_config 0x80000000.
Local Definition observed_fence_handle := sail_scalar_physical_effects observed_fence_board.
Local Definition observed_fence_mem sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_fence_machine_pmm_boundary `{FloatOps}
    initial_ram disk sectors sys h s : Prop :=
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s /\
  Sail._get_Seccfg_PMM
    (ST.register_lookup (ST.R_bitvector_64 ST.mseccfg) s) =
    MachineWord.N_to_word 2 0.

Theorem scalar_exact_board_reachable_observed_fencei_raw_round_from_decode `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info
    (sail_insn : ST.instruction) :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let raw := ST.instr_info_instbits info in
  scalar_exact_board_observed_fence_machine_pmm_boundary initial_ram disk sectors sys h s ->
  sail_macro_step observed_fence_handle step_no false (fun _ => true) s
    (observed_fence_mem sys) waiting final final_mem trace ->
  sail_macro_observes_hart_outcome observed_fence_handle step_no false s
    (observed_fence_mem sys) waiting trace HRetired ->
  sail_macro_observation observed_fence_handle step_no false initial s
    (observed_fence_mem sys) waiting trace
    (observe_sail_macro_outcome initial false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  decode32 raw = Some I_FenceI ->
  Sail.ext_decode raw = ST.returnM sail_insn ->
  (forall b state memory, exists run_trace,
    sail_run (sail_scalar_physical_effects b) (Sail.execute sail_insn)
      (state, memory) Sail.RETIRE_SUCCESS (state, memory) run_trace) ->
  waiting = false /\
  exists fetch_txns tlb,
    let h' := set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅)
      (bv_add_Z (hart_pc h) 4)) [] in
    let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
    hart_labeled_macro_step translate_addr_direct
      (board_to_platform_cfg observed_fence_board 0)
      (derive_irqs observed_fence_board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base observed_fence_board) (vb_ram_size observed_fence_board)) h
      (sys_ram sys) (mkHartMacroObservation HRetired fetch_txns) h' (sys_ram sys) /\
    hart_icache h' = ∅ /\
    sail_pc final = bv_add_Z (hart_pc h) 4 /\
    scalar_board_clocked_macro_execution observed_fence_board step_no sys h s sys' h' final /\
    scalar_exact_board_observed_fence_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    final_mem = observed_fence_mem sys' /\ scalar_board_controls_preserved s final.
Proof.
  intros initial raw Hpmm Hactual Hretired Htyped Hcompressed Hdecode Hsail_decode Hbody.
  pose proof Hpmm as ((Hreach & Hcoherent & Hboundary) & Hpmm_disabled).
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches_focused
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info raw
    (conj Hreach (conj Hcoherent Hboundary)) Hactual Hretired Htyped Hcompressed eq_refl)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & Htrace_success).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final
    final_mem trace Hboundary Hwait Hactual Hretired) as Hnone.
  pose proof (R_hart_sbuf_nil _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hbuffer.
  rewrite Hdecode in Hmatching.
  destruct Hmatching as (Hsource_fetch & Hbus & Hagree & Hfetch & Hhart & Hcache & Hframe).
  assert (Hsource_step : fetch_instr_direct
      (board_to_platform_cfg observed_fence_board 0) h fetch_txns
      (FetchOk 4 raw (Some I_FenceI) tlb ic) ->
      hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
        (fun outcome event => (outcome, event))
        (board_to_platform_cfg observed_fence_board 0)
        (derive_irqs observed_fence_board sys 0) (clint_mtime (sys_clint sys)) h
        (HRetired, HBus fetch_txns)
        (retire_to (set_icache (set_tlb h tlb) ∅) (bv_add_Z (hart_pc h) 4))).
  { intro Hsrc. eapply StepUsing_FenceI; eassumption. }
  destruct (scalar_exact_board_fence_pair_from_fetch raw I_FenceI sail_insn
    Hsail_decode Hbody sys h s step_no tlb ic ∅ fetch_txns fetched t_fetch
    Hboundary Hwait Hnone Hsource_fetch Hbus Hfetch Hframe Hsource_step)
    as (paired_trace & Hpaired & Hrun & Hpaired_outcome & Hrelated).
  pose proof (scalar_exact_board_fence_endpoint_from_pair sys h s step_no tlb ∅
    fetch_txns fetched paired_trace Hboundary Hwait Hbus Hcache Hframe Htrace_success
    Hpaired Hrun Hrelated) as (Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (Hwaiting & Hend & Hmem & _).
  rewrite <- Hend in Hclock, Hnext, Hcontrols.
  split; [exact Hwaiting|]. exists fetch_txns, tlb. intros h' sys'.
  split; [exact Hpaired|].
  assert (Hicache : hart_icache (set_sbuf
      (retire_to (set_icache (set_tlb h tlb) ∅) (bv_add_Z (hart_pc h) 4)) []) = ∅).
  { reflexivity. }
  split; [exact Hicache|].
  split.
  { symmetry. exact (R_hart_pc _ _ (scalar_exact_boundary_hart _ _ _ _ Hnext)). }
  split; [exact Hclock|].
  assert (Hreach_final :
      clos_refl_trans SysState (fun before after => exists event, sys_step observed_fence_board before event after)
        (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys').
  { destruct Hclock as [[Hschedule _ _] _].
    eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable. }
  assert (Hpmm_final :
      Sail._get_Seccfg_PMM (ST.register_lookup (ST.R_bitvector_64 ST.mseccfg) final) =
        MachineWord.N_to_word 2 0).
  { rewrite (Hcontrols (ST.R_bitvector_64 ST.mseccfg)).
    - exact Hpmm_disabled.
    - unfold scalar_board_control_registers. simpl. tauto. }
  split.
  - split.
    + split; [exact Hreach_final|].
      split; [apply icache_byte_matches_ram_empty|exact Hnext].
    + exact Hpmm_final.
  - split; [exact Hmem|exact Hcontrols].
Qed.

(** * Narrow observed FENCE.I round from an explicit matched fetch

    The source/Sail fetch match and source word decode determine
    the retiring round, with its exact boundary and trace certificate.
*)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIGeneratedDecode.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailPhysicalBus SailScalarPhysicalBus ClockBridge
  HartStateEquiv PCBridge SeqMacroOutcome TryStepSuccess
  BoundaryOutcomeAgreement BoardMmioTrace IrqEquivUpdateFull ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaBoundary
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessBoardFenceIFieldsDecode ScalarAccessBoardFenceIDecodeCompleteFocused
  ScalarAccessBoardExactPmaFenceIRawRoundSlot16.
Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_fencei_decode_execute_from_source raw :
  decode32 raw = Some I_FenceI ->
  exists instruction,
    Sail.ext_decode raw = ST.returnM instruction /\
    forall board s mem, exists trace,
      sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
        (s, mem) Sail.RETIRE_SUCCESS (s, mem) trace.
Proof.
  intro Hsource.
  pose proof (proj1 (scalar_fencei_source_decode_iff_fields_focused raw) Hsource)
    as Hword.
  set (imm := bv_extract 20 12 raw).
  set (rs := bv_extract 15 5 raw).
  set (rd := bv_extract 7 5 raw).
  exists (scalar_fencei_fields_instruction imm rs rd). split.
  - change (raw = scalar_fencei_fields_word imm rs rd) in Hword.
    rewrite (f_equal Sail.ext_decode Hword).
    apply scalar_fencei_generated_fields_decode.
  - intros board s mem.
    exists [SI.IEvent (SI.Barrier ST.Barrier_RISCV_i) tt].
    change (Sail.execute (scalar_fencei_fields_instruction imm rs rd)) with
      (Sail.execute_FENCEI imm (ST.Regidx rs) (ST.Regidx rd)).
    unfold Sail.execute_FENCEI, ST.Defs.sail_barrier.
    econstructor; [reflexivity | constructor].
Qed.

Local Definition matched_fence_board := sail_rva20s64_board_config 0x80000000.
Local Definition matched_fence_mem sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition matched_fence_handle := sail_scalar_physical_effects matched_fence_board.
Local Definition matched_fence_bus :=
  ram_bus_step (vb_ram_base matched_fence_board) (vb_ram_size matched_fence_board).

Theorem scalar_exact_board_reachable_observed_fencei_raw_round_from_matched_source
    `{FloatOps} sys h s step_no raw
    fetch_txns tlb ic fetched t_fetch :
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs matched_fence_board sys 0) (clint_mtime (sys_clint sys)) = None ->
  decode32 raw = Some I_FenceI ->
  fetch_instr_direct (board_to_platform_cfg matched_fence_board 0) h fetch_txns
    (FetchOk 4 raw (Some I_FenceI) tlb ic) ->
  bus_txns_step matched_fence_bus fetch_txns (sys_ram sys) (sys_ram sys) ->
  sail_run matched_fence_handle (Sail.fetch tt)
    (sample_retirement_state (sail_mip_before_callback s), matched_fence_mem sys)
    (ST.F_Base raw) (fetched, matched_fence_mem sys) t_fetch ->
  R_scalar_direct_translation_cache tlb fetched ->
  (forall r, r <> RocqVMProofs.SailEquiv.FenceEquiv.sail_tlb_reg ->
    ST.register_lookup r fetched = ST.register_lookup r
      (sample_retirement_state (sail_mip_before_callback s))) ->
  Forall scalar_ram_load_store_success fetch_txns ->
  (forall w f fm tr,
    sail_macro_step matched_fence_handle step_no false (fun _ => true)
      s (matched_fence_mem sys) w f fm tr -> Forall scalar_pmp_slot16_event_safe tr) ->
  scalar_pmp_slot16_not_tor_locked s ->
  exists paired_trace,
    hart_labeled_macro_step translate_addr_direct
      (board_to_platform_cfg matched_fence_board 0)
      (derive_irqs matched_fence_board sys 0) (clint_mtime (sys_clint sys))
      matched_fence_bus h (sys_ram sys)
      (mkHartMacroObservation HRetired fetch_txns)
      (set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅)
        (bv_add_Z (hart_pc h) 4)) []) (sys_ram sys) /\
    sail_macro_step matched_fence_handle step_no false (fun _ => true)
      s (matched_fence_mem sys) false
      (tick_clock_state (successful_try_step_state
        (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4))))
      (matched_fence_mem sys) paired_trace /\
    sail_macro_observes_hart_outcome matched_fence_handle step_no false s
      (matched_fence_mem sys) false paired_trace HRetired /\
    R_hart (set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅)
      (bv_add_Z (hart_pc h) 4)) [])
      (tick_clock_state (successful_try_step_state
        (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)))) /\
    scalar_board_clocked_macro_execution matched_fence_board step_no sys h s
      (scalar_source_board_tick (scalar_source_board
        (set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅)
          (bv_add_Z (hart_pc h) 4)) []) sys (sys_ram sys)))
      (set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅)
        (bv_add_Z (hart_pc h) 4)) [])
      (tick_clock_state (successful_try_step_state
        (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)))) /\
    R_scalar_exact_board_boundary 0x80000000
      (scalar_source_board_tick (scalar_source_board
        (set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅)
          (bv_add_Z (hart_pc h) 4)) []) sys (sys_ram sys)))
      (set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅)
        (bv_add_Z (hart_pc h) 4)) [])
      (tick_clock_state (successful_try_step_state
        (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)))) /\
    scalar_board_controls_preserved s
      (tick_clock_state (successful_try_step_state
        (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)))) /\
    board_mmio_trace matched_fence_board fetch_txns = [] /\
    hart_icache (set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅)
      (bv_add_Z (hart_pc h) 4)) []) = ∅ /\
    Forall scalar_pmp_slot16_event_safe paired_trace /\
    scalar_pmp_slot16_not_tor_locked
      (tick_clock_state (successful_try_step_state
        (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)))) /\
    (forall w f fm tr,
      sail_macro_step matched_fence_handle step_no false (fun _ => true)
        s (matched_fence_mem sys) w f fm tr ->
      w = false /\
      f = tick_clock_state (successful_try_step_state
        (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4))) /\
      fm = matched_fence_mem sys /\ tr = paired_trace /\
      sail_macro_observes_hart_outcome matched_fence_handle step_no false s
        (matched_fence_mem sys) w tr HRetired).
Proof.
  intros Hboundary Hwait Hnone Hsource_decode Hsource_fetch Hbus Hfetch Hcache
    Hframe Htxns Hsafe Hguard.
  destruct (scalar_fencei_decode_execute_from_source raw Hsource_decode)
    as (instruction & Hsail_decode & Hexecute).
  assert (Hsource_step : (fetch_instr_direct (board_to_platform_cfg matched_fence_board 0) h fetch_txns
      (FetchOk 4 raw (Some I_FenceI) tlb ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event))
      (board_to_platform_cfg matched_fence_board 0)
      (derive_irqs matched_fence_board sys 0) (clint_mtime (sys_clint sys)) h
      (HRetired, HBus fetch_txns)
      (retire_to (set_icache (set_tlb h tlb) ∅) (bv_add_Z (hart_pc h) 4)))).
  { intro Hf. eapply StepUsing_FenceI; [exact Hwait | exact Hnone | exact Hf |].
    exact (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary). }
  destruct (scalar_exact_board_fencei_raw_round_from_fetch_slot16
      sys h s step_no raw instruction
      tlb ic fetched t_fetch fetch_txns Hboundary Hwait Hnone Hsail_decode
      Hexecute Hsource_fetch Hbus Hfetch Hcache Hframe Htxns
      Hsource_step Hsafe Hguard)
    as (paired_trace & Hpaired_source & Hpaired & Hpaired_outcome & Hrelated
      & Hclock & Hexact & Hcontrols & Hmmio & Hicache & Hsafe_trace & Hguard_final & Hdet).
  exists paired_trace.
  split; [exact Hpaired_source|]. split; [exact Hpaired|].
  split; [exact Hpaired_outcome|]. split; [exact Hrelated|].
  split; [exact Hclock|]. split; [exact Hexact|].
  split; [exact Hcontrols|]. split; [exact Hmmio|].
  split; [exact Hicache|]. split; [exact Hsafe_trace|].
  split; [exact Hguard_final|exact Hdet].
Qed.

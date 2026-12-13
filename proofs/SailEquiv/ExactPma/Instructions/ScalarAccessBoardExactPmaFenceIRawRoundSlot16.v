(** * Exact-PMA raw FENCE.I round with an explicit slot-16 phase certificate *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailPhysicalBus SailScalarPhysicalBus ClockBridge
  HartStateEquiv PCBridge FenceEquiv SeqMacroOutcome HartTranslationPolicy TryStepSuccess
  BoundaryOutcomeAgreement BoardMmioTrace IrqEquivUpdateFull ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFenceIRawRound ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_fencei_raw_round_from_fetch_slot16 `{FloatOps}
    sys h s step_no raw sail_insn tlb ic fetched t_fetch txns :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  Sail.ext_decode raw = ST.returnM sail_insn ->
  (forall b state memory, exists run_trace,
    sail_run (sail_scalar_physical_effects b) (Sail.execute sail_insn)
      (state, memory) Sail.RETIRE_SUCCESS (state, memory) run_trace) ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some I_FenceI) tlb ic) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) txns ram ram ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
    (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  R_scalar_direct_translation_cache tlb fetched ->
  (forall r, r <> sail_tlb_reg ->
    ST.register_lookup r fetched = ST.register_lookup r sampled) ->
  Forall scalar_ram_load_store_success txns ->
  (fetch_instr_direct cfg h txns (FetchOk 4 raw (Some I_FenceI) tlb ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h
      (HRetired, HBus txns)
      (retire_to (set_icache (set_tlb h tlb) ∅) (bv_add_Z (hart_pc h) 4))) ->
  (forall waiting final final_mem trace,
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem waiting final final_mem trace -> Forall scalar_pmp_slot16_event_safe trace) ->
  scalar_pmp_slot16_not_tor_locked s ->
  exists paired_trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation HRetired txns)
      (set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅)
        (bv_add_Z (hart_pc h) 4)) []) ram /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem false (tick_clock_state (successful_try_step_state body)) mem paired_trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem false paired_trace HRetired /\
    R_hart (set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅)
      (bv_add_Z (hart_pc h) 4)) [])
      (tick_clock_state (successful_try_step_state body)) /\
    scalar_board_clocked_macro_execution board step_no sys h s
      (scalar_source_board_tick (scalar_source_board
        (set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅)
          (bv_add_Z (hart_pc h) 4)) []) sys ram))
      (set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅)
        (bv_add_Z (hart_pc h) 4)) [])
      (tick_clock_state (successful_try_step_state body)) /\
    R_scalar_exact_board_boundary 0x80000000
      (scalar_source_board_tick (scalar_source_board
        (set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅)
          (bv_add_Z (hart_pc h) 4)) []) sys ram))
      (set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅)
        (bv_add_Z (hart_pc h) 4)) [])
      (tick_clock_state (successful_try_step_state body)) /\
    scalar_board_controls_preserved s (tick_clock_state (successful_try_step_state body)) /\
    board_mmio_trace board txns = [] /\
    hart_icache (set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅)
      (bv_add_Z (hart_pc h) 4)) []) = ∅ /\
    Forall scalar_pmp_slot16_event_safe paired_trace /\
    scalar_pmp_slot16_not_tor_locked
      (tick_clock_state (successful_try_step_state body)) /\
    (forall w f fm tr,
      sail_macro_step (sail_scalar_physical_effects board) step_no false
        (fun _ => true) s mem w f fm tr ->
      w = false /\ f = tick_clock_state (successful_try_step_state body) /\
      fm = mem /\ tr = paired_trace /\
      sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
        step_no false s mem w tr HRetired).
Proof.
  intros board cfg irqs mtime ram mem sampled body Hboundary Hwait Hnone
    Hdecode Hexecute Hsource_fetch Hbus Hfetch Hcache Hframe Htxns Hsource_step
    Hsafe Hguard.
  destruct (scalar_exact_board_fencei_raw_round_from_fetch
    sys h s step_no raw sail_insn tlb ic fetched t_fetch txns
    Hboundary Hwait Hnone Hdecode Hexecute Hsource_fetch Hbus Hfetch Hcache
    Hframe Htxns Hsource_step)
    as (paired_trace & Hsource & Hpaired & Houtcome & Hrelated & Hclock & Hexact
      & Hcontrols & Hmmio & Hicache & Hdet).
  pose proof (Hsafe _ _ _ _ Hpaired) as Hsafe_trace.
  pose proof (sail_scalar_trace_preserves_pmp_slot16 _ _ _ _ _ _ _
    Hpaired Hsafe_trace Hguard) as Hguard_final.
  exists paired_trace.
  split; [exact Hsource|].
  split; [exact Hpaired|].
  split; [exact Houtcome|].
  split; [exact Hrelated|].
  split; [exact Hclock|].
  split; [exact Hexact|].
  split; [exact Hcontrols|].
  split; [exact Hmmio|].
  split; [exact Hicache|].
  split; [exact Hsafe_trace|].
  split; [exact Hguard_final|exact Hdet].
Qed.

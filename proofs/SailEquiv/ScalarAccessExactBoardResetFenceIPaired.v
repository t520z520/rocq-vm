(** * Lean exact-reset paired FENCE.I round *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import PCBridge.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetAlignedFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFenceIRawRound.
From RocqVMProofs.SailEquiv Require Import BareFetch.
From RocqVMProofs.SailEquiv Require Import RamChunks.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import TryStepSuccess.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_fencei_round_from_decode `{FloatOps} ram disk sectors (sail_insn : ST.instruction) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let raw := ram_word32 ram (hart_pc h) in
  decode32 raw = Some I_FenceI ->
  bv_extract 0 2 raw = Z_to_bv 2 3 ->
  Sail.ext_decode raw = ST.returnM sail_insn ->
  (forall b state memory, exists run_trace,
    sail_run (sail_scalar_physical_effects b) (Sail.execute sail_insn)
      (state, memory) Sail.RETIRE_SUCCESS (state, memory) run_trace) ->
  exists sys' h' final trace fetch_txns,
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false final mem trace /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation HRetired fetch_txns) h' ram /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) 0 false
      s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board 0 sys h s sys' h' final /\
    R_scalar_exact_board_boundary 0x80000000 sys' h' final /\
    scalar_board_controls_preserved s final /\
    board_mmio_trace board fetch_txns = [] /\
    hart_icache h' = ∅ /\ hart_pc h' = bv_add_Z (hart_pc h) 4 /\
    sail_pc final = bv_add_Z (hart_pc h) 4 /\
    (forall w f fm tr,
      sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
        s mem w f fm tr ->
      w = false /\ f = final /\ fm = mem /\ tr = trace /\
      sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) 0 false
        s mem w tr HRetired).
Proof.
  intros board cfg sys h s mem raw Hdecode Hword Hsail_decode Hbody.
  set (sampled := sample_retirement_state (sail_mip_before_callback s)).
  assert (Hsize : 4 <= 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors Hsize) as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  pose proof (scalar_board_reset_pending_interrupt_none 0x80000000 ram disk sectors) as Hnone.
  destruct (scalar_exact_board_reset_fencei_lean_fetch ram disk sectors Hword)
    as (filled & t_fetch & Hsource_fetch & Hbus & Hicache & Hfetch & Hfetched & Hcache).
  change (fetch_instr_direct cfg h (fetch32_txns ram (hart_pc h))
    (FetchOk 4 raw (decode32 raw) (hart_tlb h) filled)) in Hsource_fetch.
  rewrite Hdecode in Hsource_fetch.
  assert (Hsafe : Forall scalar_ram_load_store_success (fetch32_txns ram (hart_pc h))).
  { unfold fetch32_txns. cbn [ram_read_txn].
    constructor; [split; [exact I|eexists; reflexivity]|].
    constructor; [split; [exact I|eexists; reflexivity]|constructor]. }
  assert (Hsource_step : fetch_instr_direct cfg h (fetch32_txns ram (hart_pc h))
      (FetchOk 4 raw (Some I_FenceI) (hart_tlb h) filled) ->
      hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
        (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) h
        (HRetired, HBus (fetch32_txns ram (hart_pc h)))
        (retire_to (set_icache (set_tlb h (hart_tlb h)) ∅) (bv_add_Z (hart_pc h) 4))).
  { intro Hf. eapply StepUsing_FenceI;
      [exact (proj1 scalar_board_reset_hart_quiescent)
      | exact Hnone | exact Hf
      | exact (proj1 (proj2 scalar_board_reset_hart_quiescent))]. }
  destruct (scalar_exact_board_fencei_raw_round_from_fetch
      sys h s 0 raw sail_insn (hart_tlb h) filled sampled t_fetch
      (fetch32_txns ram (hart_pc h))
      Hboundary eq_refl Hnone Hsail_decode Hbody Hsource_fetch Hbus Hfetch
      Hcache (fun _ _ => eq_refl) Hsafe Hsource_step)
    as (trace & Hsource & Hpaired & Houtcome & Hrelated & Hclock & Hexact
       & Hcontrols & Hmmio & Hempty_ic & Hdet).
  exists (scalar_source_board_tick (scalar_source_board
      (set_sbuf (retire_to (set_icache (set_tlb h (hart_tlb h)) ∅)
        (bv_add_Z (hart_pc h) 4)) []) sys ram)),
    (set_sbuf (retire_to (set_icache (set_tlb h (hart_tlb h)) ∅)
      (bv_add_Z (hart_pc h) 4)) []), (tick_clock_state (successful_try_step_state
        (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)))), trace,
    (fetch32_txns ram (hart_pc h)).
  split; [exact Hpaired|].
  split; [exact Hsource|].
  split; [exact Houtcome|].
  split; [exact Hclock|].
  split; [exact Hexact|].
  split; [exact Hcontrols|].
  split; [exact Hmmio|].
  split; [exact Hempty_ic|].
  split; [reflexivity|].
  split.
  { symmetry. exact (R_hart_pc _ _ Hrelated). }
  exact Hdet.
Qed.

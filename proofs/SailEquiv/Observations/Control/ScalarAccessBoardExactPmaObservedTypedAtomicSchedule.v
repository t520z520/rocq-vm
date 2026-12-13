(** * Give typed atomic retirements exact labels with alignment recovered from execution *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule ICacheBoundary LrScEquiv
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaBaseAluSchedule ScalarAccessBoardExactPmaObservedAtomicAlignment
  ScalarAccessBoardExactPmaObservedLrRouteSchedule ScalarAccessBoardExactPmaObservedScRouteSchedule
  ScalarAccessBoardExactPmaObservedAmoRouteSchedule
  ScalarAccessBoardExactPmaSc ScalarAccessBoardExactPmaAmo.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Definition scalar_observed_typed_base_retirement i s mem waiting trace info : Prop :=
  sail_macro_observation handle (input_step_no i) (input_exit_wait i)
    (ST.HART_ACTIVE tt) s mem waiting trace
    (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))) /\
  ST.instr_info_compressed info = false.

Local Lemma scalar_typed_base_retirement_of_clocked_observation
    i sys s waiting final final_mem trace info :
  input_exit_wait i = false ->
  macro_ticks_once i ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  scalar_observed_typed_base_retirement i s (board_memory sys) waiting trace info ->
  scalar_typed_base_retirement sys s (input_step_no i) waiting final final_mem trace info.
Proof.
  intros Hexit Htick Hrun (Htyped & Hcompressed).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hinitial.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hinitial.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  rewrite <- Hinitial in Htyped.
  exact (conj Hfixed (conj Hretired (conj Htyped Hcompressed))).
Qed.

Definition scalar_exact_board_observed_typed_lr_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info aw aq rl rd rs1,
      scalar_observed_typed_base_retirement i s mem waiting trace info /\
      decode32 (ST.instr_info_instbits info) = Some (I_LR aw aq rl rd rs1).

Section TypedAtomicMatchers.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_observed_typed_lr_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors scalar_exact_board_observed_typed_lr_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  apply (scalar_exact_board_observed_aligned_lr_outcome_matcher initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hrun].
  refine (conj Hexit (conj Htick _)).
  intros sys' h' waiting' final' mem' trace' Hmem Hrelated Hrun'.
  destruct (Hadmit waiting' final' mem' trace' Hrun') as (info & aw & aq & rl & rd & rs1 & Htyped & Hdecode).
  rewrite Hmem in Htyped, Hrun'.
  pose proof (scalar_typed_base_retirement_of_clocked_observation
    i sys' s waiting' final' mem' trace' info Hexit Htick Hrun' Htyped) as Hretired.
  pose proof (scalar_exact_board_typed_lr_retirement_aligned initial_ram disk sectors sys' h' s
    (input_step_no i) waiting' final' mem' trace' info aw aq rl rd rs1
    (conj Hrelated Hpmm) Hretired Hdecode) as Haligned.
  destruct Htyped as (Hobserve & Hcompressed).
  exists info, aw, aq, rl, rd, rs1. rewrite Hmem.
  exact (conj Hobserve (conj Hcompressed (conj Hdecode Haligned))).
Qed.


Definition scalar_exact_board_observed_typed_sc_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info aw aq rl rd rs1 rs2,
      let raw := ST.instr_info_instbits info in
      scalar_observed_typed_base_retirement i s mem waiting trace info /\
      decode32 raw = Some (I_SC aw aq rl rd rs1 rs2) /\
      (forall fetch_txns fetch_tlb ic walk pa tlb_data,
        fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) fetch_tlb ic) ->
        translate_addr_direct cfg (hart_csr h) fetch_tlb (hart_priv h) AccStore
          (read_xreg h rs1) walk (TransOk pa tlb_data) ->
        bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk
          (sys_ram sys) (sys_ram sys) ->
        range_contains (vb_ram_base board) (vb_ram_size board) pa (atomic_width_to_access aw) = true ->
        pmp_check (csr_pmp (hart_csr h)) (effective_priv (hart_csr h) (hart_priv h) AccStore)
          pa (atomic_width_to_access aw) AccStore = true ->
        reservation_matches cfg (hart_reservation h) pa = true ->
        icache_byte_matches_ram (scalar_exact_sc_ram_after aw true (sys_ram sys) pa (read_xreg h rs2)) ic).

Theorem scalar_exact_board_observed_typed_sc_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors scalar_exact_board_observed_typed_sc_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  apply (scalar_exact_board_observed_aligned_sc_outcome_matcher initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hrun].
  refine (conj Hexit (conj Htick _)).
  intros sys' h' waiting' final' mem' trace' Hmem Hrelated Hrun'.
  destruct (Hadmit sys' h' waiting' final' mem' trace' Hmem Hrelated Hrun')
    as (info & aw & aq & rl & rd & rs1 & rs2 & Htyped & Hdecode & Hcache).
  rewrite Hmem in Htyped, Hrun'.
  pose proof (scalar_typed_base_retirement_of_clocked_observation
    i sys' s waiting' final' mem' trace' info Hexit Htick Hrun' Htyped) as Hretired.
  pose proof (scalar_exact_board_typed_sc_retirement_aligned initial_ram disk sectors sys' h' s
    (input_step_no i) waiting' final' mem' trace' info aw aq rl rd rs1 rs2
    (conj Hrelated Hpmm) Hretired Hdecode) as Haligned.
  destruct Htyped as (Hobserve & Hcompressed).
  exists info, aw, aq, rl, rd, rs1, rs2. rewrite Hmem.
  exact (conj Hobserve (conj Hcompressed (conj Hdecode (conj Haligned Hcache)))).
Qed.


Definition scalar_exact_board_observed_typed_amo_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info aw op aq rl rd rs1 rs2,
      let raw := ST.instr_info_instbits info in
      scalar_observed_typed_base_retirement i s mem waiting trace info /\
      decode32 raw = Some (I_AMO aw op aq rl rd rs1 rs2) /\
      (forall fetch_txns fetch_tlb ic walk pa tlb_data,
        fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) fetch_tlb ic) ->
        translate_addr_direct cfg (hart_csr h) fetch_tlb (hart_priv h) AccAMO
          (read_xreg h rs1) walk (TransOk pa tlb_data) ->
        bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk
          (sys_ram sys) (sys_ram sys) ->
        pmp_check (csr_pmp (hart_csr h)) (effective_priv (hart_csr h) (hart_priv h) AccAMO)
          pa (atomic_width_to_access aw) AccAMO = true ->
        range_contains (vb_ram_base board) (vb_ram_size board) pa (atomic_width_to_access aw) = true ->
        icache_byte_matches_ram (scalar_exact_amo_ram_after aw op (sys_ram sys) pa (read_xreg h rs2)) ic).

Theorem scalar_exact_board_observed_typed_amo_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors scalar_exact_board_observed_typed_amo_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  apply (scalar_exact_board_observed_aligned_amo_outcome_matcher initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hrun].
  refine (conj Hexit (conj Htick _)).
  intros sys' h' waiting' final' mem' trace' Hmem Hrelated Hrun'.
  destruct (Hadmit sys' h' waiting' final' mem' trace' Hmem Hrelated Hrun')
    as (info & aw & op & aq & rl & rd & rs1 & rs2 & Htyped & Hdecode & Hcache).
  rewrite Hmem in Htyped, Hrun'.
  pose proof (scalar_typed_base_retirement_of_clocked_observation
    i sys' s waiting' final' mem' trace' info Hexit Htick Hrun' Htyped) as Hretired.
  pose proof (scalar_exact_board_typed_amo_retirement_aligned initial_ram disk sectors sys' h' s
    (input_step_no i) waiting' final' mem' trace' info aw op aq rl rd rs1 rs2
    (conj Hrelated Hpmm) Hretired Hdecode) as Haligned.
  destruct Htyped as (Hobserve & Hcompressed).
  exists info, aw, op, aq, rl, rd, rs1, rs2. rewrite Hmem.
  exact (conj Hobserve (conj Hcompressed (conj Hdecode (conj Haligned Hcache)))).
Qed.

End TypedAtomicMatchers.

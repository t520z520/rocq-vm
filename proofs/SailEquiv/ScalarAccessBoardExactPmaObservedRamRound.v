(** * Match either ordinary RAM retirement at the reachable exact boundary *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunBindInversion SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge
  SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule IrqEquivUpdateFull MemComposition
  ScalarAccessPointerMask ScalarAccessBoardControls ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessObservedRetirementActive
  ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaReachableLoadReflect ScalarAccessBoardExactPmaReachableStoreReflect.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_ram_round_covered_with_cache_policy `{FloatOps}
    (policy : scalar_exact_board_ram_store_cache_policy) i sys h s waiting trace : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let mem := board_memory sys in
  input_exit_wait i = false /\ macro_ticks_once i /\
  sail_macro_observes_hart_outcome handle (input_step_no i) false s mem waiting trace HRetired /\
  ((exists w signed (imm : bv 12) rs rd fetched t_fetch,
      (w = W8 -> signed = true) /\
      sail_run handle (Sail.fetch tt) (sampled, mem)
        (ST.F_Base (encode_load w signed imm rs rd)) (fetched, mem) t_fetch /\
      scalar_exact_board_ram_load_route sys h w signed imm rs rd fetched) \/
   (exists w (imm : bv 12) rs1 rs2 fetched t_fetch,
      sail_run handle (Sail.fetch tt) (sampled, mem)
        (ST.F_Base (encode_store w imm rs1 rs2)) (fetched, mem) t_fetch /\
      scalar_exact_board_ram_store_route sys h w imm rs1 rs2 /\
      policy sys h w imm rs1 rs2)).

Definition scalar_exact_board_observed_ram_round_covered `{FloatOps} i sys h s waiting trace : Prop :=
  scalar_exact_board_observed_ram_round_covered_with_cache_policy scalar_exact_board_ram_store_icache_disjoint i sys h s waiting trace.

Theorem scalar_exact_board_match_observed_ram_round_with_cache_policy `{FloatOps}
    (policy : scalar_exact_board_ram_store_cache_policy) initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_ram_store_cache_policy_sound policy ->
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_pmm_disabled s PrivM ->
  scalar_exact_board_observed_ram_round_covered_with_cache_policy policy i sys h s waiting trace ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  input_exit_wait i = false /\ macro_ticks_once i /\
  exists sys' h' txns,
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      h (sys_ram sys) (mkHartMacroObservation HRetired txns) h' (sys_ram sys') /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final /\
    waiting = false /\ final_mem = board_memory sys' /\
    scalar_board_controls_preserved s final.
Proof.
  intros Hsound Hinvariant Hpmm (Hexit & Htick & Hretired & Hcases) Hactual.
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (scalar_source_hart_active_from_retirement handle (input_step_no i) false
    h s (board_memory sys) waiting trace
    (scalar_exact_boundary_hart _ _ _ _ Hboundary) Hretired) as Hactive.
  assert (Hfixed : sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) waiting final final_mem trace).
  { rewrite Hexit in Hactual.
    unfold sail_macro_step, sail_macro_program in *.
    apply sail_run_bind_decompose in Hactual.
    destruct Hactual as (result & middle & before & after & Hmain & Hclock & ->).
    eapply sail_run_bind; [exact Hmain|]. now rewrite Htick in Hclock. }
  split; [exact Hexit|]. split; [exact Htick|].
  destruct Hcases as [(w & signed & imm & rs & rd & fetched & t_fetch & Hwidth & Hfetch & Hroute)
      | (w & imm & rs1 & rs2 & fetched & t_fetch & Hfetch & Hroute & Havoid)].
  - destruct (scalar_exact_board_reachable_observed_ram_load_reflects_with_controls initial_ram disk sectors
      sys h s (input_step_no i) w signed imm rs rd fetched t_fetch waiting final final_mem trace
      Hinvariant Hwidth Hactive Hfetch (fun _ => Hpmm) Hroute Hfixed Hretired)
      as (fetch_txns & data_txns & retired & Hsource & Hclocked & Hnext & Hwaiting & Hmem & Hcontrols).
    exists (scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys))), retired,
      (fetch_txns ++ data_txns).
    exact (conj Hsource (conj Hclocked (conj Hnext (conj Hwaiting (conj Hmem Hcontrols))))).
  - destruct (scalar_exact_board_reachable_observed_ram_store_reflects_with_cache_preservation initial_ram disk sectors
      sys h s (input_step_no i) w imm rs1 rs2 fetched t_fetch waiting final final_mem trace
      Hinvariant Hactive Hfetch (fun _ => Hpmm) Hroute (Hsound sys h w imm rs1 rs2 Havoid) Hfixed Hretired)
      as (fetch_txns & data_txns & retired & ram & Hsource & Hclocked & Hnext & Hwaiting & Hmem & Hcontrols).
    exists (scalar_source_board_tick (scalar_source_board retired sys ram)), retired,
      (fetch_txns ++ data_txns).
    exact (conj Hsource (conj Hclocked (conj Hnext (conj Hwaiting (conj Hmem Hcontrols))))).
Qed.

Theorem scalar_exact_board_match_observed_ram_round `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_pmm_disabled s PrivM ->
  scalar_exact_board_observed_ram_round_covered i sys h s waiting trace ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  input_exit_wait i = false /\ macro_ticks_once i /\
  exists sys' h' txns,
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      h (sys_ram sys) (mkHartMacroObservation HRetired txns) h' (sys_ram sys') /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final /\
    waiting = false /\ final_mem = board_memory sys' /\
    scalar_board_controls_preserved s final.
Proof.
  exact (scalar_exact_board_match_observed_ram_round_with_cache_policy
    scalar_exact_board_ram_store_icache_disjoint initial_ram disk sectors i sys h s
    waiting final final_mem trace scalar_exact_board_ram_store_icache_disjoint_sound).
Qed.

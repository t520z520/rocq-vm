(** * Give aligned SC an exact label after recovering its access route *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule LrScEquiv
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBaseAluSchedule
  ICacheBoundary ScalarAccessAtomicDecodeOpcode ScalarAccessBoardExactPmaSc
  ScalarAccessBoardExactPmaObservedSc ScalarAccessBoardExactPmaObservedScRoute.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ExactObservedSc.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_aligned_sc_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info aw aq rl rd rs1 rs2,
      let raw := ST.instr_info_instbits info in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      decode32 raw = Some (I_SC aw aq rl rd rs1 rs2) /\
      is_aligned (read_xreg h rs1) (atomic_width_to_access aw) = true /\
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

Theorem scalar_exact_board_observed_aligned_sc_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_aligned_sc_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hrun)
    as (info & aw & aq & rl & rd & rs1 & rs2 & Htyped & Hcompressed & Hdecode & Halign & Hpolicy).
  pose proof (scalar_decoded_sc_opcode _ _ _ _ _ _ _ Hdecode) as Hop.
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite <- Hactive in Htyped.
  destruct (scalar_exact_board_reachable_observed_aligned_sc_route
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info aw aq rl rd rs1 rs2
    (conj Hinvariant Hpmm) Hfixed Hretired Htyped Hcompressed Hop Hdecode Halign)
    as (Hwait & fetch_txns & fetch_tlb & ic & fetched & tf & Hmatch & Hsafe &
      walk & pa & tlb_data & Htranslate & Hwalk & Hrange & Hpmp_data).
  pose proof (proj1 Hmatch) as Hsource.
  pose proof (Hpolicy fetch_txns fetch_tlb ic walk pa tlb_data Hsource Htranslate Hwalk Hrange Hpmp_data)
    as Hcache.
  destruct (scalar_exact_board_reachable_observed_sc_from_served_fetch
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    (ST.instr_info_instbits info) aw aq rl rd rs1 rs2 fetch_txns fetch_tlb ic fetched tf walk pa tlb_data
    (conj Hinvariant Hpmm) Hfixed Hretired Hwait Hop Hdecode Hmatch Hsafe Halign Hrange Hpmp_data
    Htranslate Hwalk Hcache)
    as (Hlabel & _ & _ & Hclock & Hnext & _ & Hmemory & Hcontrols).
  set (matched := reservation_matches cfg (hart_reservation h) pa).
  set (data := read_xreg h rs2).
  set (ram_after := scalar_exact_sc_ram_after aw matched (sys_ram sys) pa data).
  set (writeback := write_xreg
    (set_reservation (set_icache (set_tlb h tlb_data) ic) None) rd (sail_sc_result_value matched)).
  set (retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board retired sys ram_after)).
  exists sys', retired,
    (mkHartMacroObservation HRetired (fetch_txns ++ scalar_exact_sc_data_bus aw matched pa data walk)).
  split; [exact Hmemory|].
  constructor; [exact Hlabel| |exact Hclock|exact Hnext|exact Hcontrols].
  now rewrite Hexit.
Qed.

End ExactObservedSc.

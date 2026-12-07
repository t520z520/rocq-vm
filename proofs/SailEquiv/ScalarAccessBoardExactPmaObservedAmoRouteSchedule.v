(** * Give aligned AMO an exact label after recovering its access route *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule AmoEquivRam
  ScalarAccessAmoEncoding
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBaseAluSchedule
  ICacheBoundary ScalarAccessAmoDecodeComplete ScalarAccessBoardExactPmaAmo
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaObservedAmoRoute.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ExactObservedAmo.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_aligned_amo_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info aw op aq rl rd rs1 rs2,
      let raw := ST.instr_info_instbits info in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      decode32 raw = Some (I_AMO aw op aq rl rd rs1 rs2) /\
      is_aligned (read_xreg h rs1) (atomic_width_to_access aw) = true /\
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

Theorem scalar_exact_board_observed_aligned_amo_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_aligned_amo_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hrun)
    as (info & aw & op & aq & rl & rd & rs1 & rs2 & Htyped & Hcompressed & Hdecode & Halign & Hpolicy).
  pose proof (scalar_decoded_amo_is_symbolic _ aw op aq rl rd rs1 rs2 Hdecode) as Hbits.
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite <- Hactive in Htyped.
  pose proof Hinvariant as (_ & _ & Hboundary).
  destruct (scalar_exact_board_reachable_observed_aligned_amo_route
    initial_ram disk sectors i sys h s waiting final final_mem trace info aw op aq rl rd rs1 rs2
    (conj Hinvariant Hpmm) Hfixed Hretired Htyped Hcompressed Hbits Halign)
    as (Hwait & fetch_txns & fetch_tlb & ic & fetched & tf & walk & pa & tlb_data &
      Hmatch & Hsafe & Htranslate & Hwalk & Hpmp_data & Hrange).
  pose proof (proj1 Hmatch) as Hsource.
  rewrite <- Hbits in Hsource.
  pose proof (Hpolicy fetch_txns fetch_tlb ic walk pa tlb_data Hsource Htranslate Hwalk Hpmp_data Hrange)
    as Hcache.
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace Hboundary Hwait Hfixed Hretired) as Hnone.
  destruct (scalar_exact_board_amo_success_from_matched_policy_with_label
    initial_ram disk sectors i sys h s aw op aq rl rd rs1 rs2 fetch_txns fetch_tlb ic
    fetched tf walk pa tlb_data Hinvariant Hwait Hnone Hmatch Hsafe
    (fun _ => Hpmm) Halign Htranslate Hwalk Hpmp_data Hrange Hcache)
    as (sys' & h' & paired & paired_trace & _ & Hpaired & Hnext & Hlabel & Hclock & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hpaired)
    as (_ & Hend & Hmemory & _).
  subst paired.
  set (w := atomic_width_to_access aw).
  set (txn := (BusAMO pa w op (read_xreg h rs2), BusOk (sail_amo_old_word (sys_ram sys) pa w))).
  exists sys', h', (mkHartMacroObservation HRetired (fetch_txns ++ walk ++ [txn])).
  split; [exact Hmemory|].
  constructor; [exact Hlabel| |exact Hclock|exact Hnext|exact Hcontrols].
  now rewrite Hexit.
Qed.

End ExactObservedAmo.

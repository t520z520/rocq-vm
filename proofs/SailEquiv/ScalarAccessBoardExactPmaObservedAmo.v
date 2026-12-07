(** * Relate actual aligned AMO retirement to its labelled read-modify-write *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule ICacheBoundary AmoEquivRam
  ScalarAccessAmoEncoding ScalarAccessBoardControls ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaAmo ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaRetiredBaseFetch.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_served_amo_route sys h aw op rs1 rs2 fetch_tlb (ic : ICacheState) : Prop :=
  let ram := sys_ram sys in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccAMO in
  let va := read_xreg h rs1 in
  let w := atomic_width_to_access aw in
  is_aligned va w = true /\
  exists walk pa tlb_data,
    translate_addr_direct cfg cs fetch_tlb priv AccAMO va walk (TransOk pa tlb_data) /\
    bus_txns_step bus walk ram ram /\
    pmp_check (csr_pmp cs) eff pa w AccAMO = true /\
    range_contains (vb_ram_base board) (vb_ram_size board) pa w = true /\
    icache_byte_matches_ram (scalar_exact_amo_ram_after aw op ram pa (read_xreg h rs2)) ic.

Theorem scalar_exact_board_reachable_observed_amo_retires `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace info aw op aq rl rd rs1 rs2 :
  let ram := sys_ram sys in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let raw := scalar_amo_word aw op aq rl rs1 rs2 rd in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  sail_macro_step handle (input_step_no i) false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle (input_step_no i) false s (board_memory sys) waiting trace HRetired ->
  sail_macro_observation handle (input_step_no i) false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  ST.instr_info_instbits info = raw ->
  (forall fetch_txns fetch_tlb ic,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) fetch_tlb ic) ->
    scalar_exact_board_served_amo_route sys h aw op rs1 rs2 fetch_tlb ic) ->
  exists sys' h' fetch_txns walk pa,
    let w := atomic_width_to_access aw in
    let txn := (BusAMO pa w op (read_xreg h rs2), BusOk (sail_amo_old_word ram pa w)) in
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ walk ++ [txn])) h' (sys_ram sys') /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final /\
    waiting = false /\ final_mem = board_memory sys' /\ scalar_board_controls_preserved s final.
Proof.
  intros ram initial raw (Hinvariant & Hmachine) Hactual Hretired Htyped Hcompressed Hbits Hpolicy.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info raw
    Hinvariant Hactual Hretired Htyped Hcompressed Hbits)
    as (Hactive & fetch_txns & fetch_tlb & ic & fetched & t_fetch & Hmatch & Hsafe).
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i) waiting final
    final_mem trace Hboundary Hactive Hactual Hretired) as Hno_irq.
  pose proof (proj1 Hmatch) as Hsource.
  destruct (Hpolicy fetch_txns fetch_tlb ic Hsource)
    as (Halign & walk & pa & tlb_data & Htranslate & Hwalk & Hpmp & Hrange & Hwritten_cache).
  destruct (scalar_exact_board_amo_success_from_matched_policy_with_label
    initial_ram disk sectors i sys h s aw op aq rl rd rs1 rs2 fetch_txns fetch_tlb ic
    fetched t_fetch walk pa tlb_data Hinvariant Hactive Hno_irq Hmatch Hsafe
    (fun _ => Hmachine) Halign Htranslate Hwalk Hpmp Hrange Hwritten_cache)
    as (sys' & h' & paired & paired_trace & _ & Hpaired & Hnext & Hlabel & Hclock & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hpaired)
    as (Hwaiting & Hend & Hmemory & _).
  subst paired.
  exists sys', h', fetch_txns, walk, pa.
  exact (conj Hlabel (conj Hclock (conj Hnext (conj Hwaiting (conj Hmemory Hcontrols))))).
Qed.

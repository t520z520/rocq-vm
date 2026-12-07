(** * Replay an observed RAM LOAD from a reachable exact board *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PCBridge ClockBridge
  SeqMacroOutcome IrqEquivUpdateFull MemComposition BoundaryOutcomeAgreement
  ScalarAccessPointerMask ICacheBoundary ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaSplitLoadExecutionReflect ScalarAccessBoardExactPmaObservedRamLoad.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_exact_board_ram_load_route sys h w (signed : bool) (imm : bv 12) rs rd fetched : Prop :=
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := encode_load w signed imm rs rd in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let room := 4096 - bv_unsigned va mod 4096 in
  let single_route := fun tlb1 => forall walk pa tlb2,
    translate_addr_direct cfg cs tlb1 priv AccLoad va walk (TransOk pa tlb2) ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa in
  (forall fetch_txns tlb1 ic1,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) ->
    bus_txns_step bus fetch_txns ram ram ->
    if is_aligned va w then single_route tlb1
    else if translation_active cs eff && (room <? width_bytes_Z w) then
      scalar_exact_board_split_load_ram_permissions (set_tlb h tlb1) entry rom ram va w room
    else single_route tlb1).

Theorem scalar_exact_board_reachable_observed_ram_load_reflects_with_controls `{FloatOps}
    initial_ram disk sectors sys h s step_no w (signed : bool) (imm : bv 12) rs rd
    fetched t_fetch waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let raw := encode_load w signed imm rs rd in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  (w = W8 -> signed = true) ->
  hart_wait h = false ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state (sail_mip_before_callback s), mem)
    (ST.F_Base raw) (fetched, mem) t_fetch ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  scalar_exact_board_ram_load_route sys h w signed imm rs rd fetched ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  exists fetch_txns data_txns retired,
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final retired final /\
    waiting = false /\ final_mem = mem /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff raw
    (Hreach & Hcoherent & Hboundary) Hwidth Hwait Hactual Hpmm_m Hroute Hrun Hretired.
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final
    final_mem trace Hboundary Hwait Hrun Hretired) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & _ & _ & _ & _ & Hpmm).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched t_fetch
    Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (fetch_txns & tlb1 & ic1 & Hmatch & _).
  pose proof Hmatch as (Hsource_fetch & Hfetch_bus & _).
  destruct (scalar_exact_board_observed_ram_load_reflects_with_controls sys h s step_no w signed imm rs rd
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace Hwidth Hboundary Hwait Hnone
    Hmatch Hpaging Hsatp Hstatus Hlegal (Hpmm eff Hpmm_m)
    (Hroute fetch_txns tlb1 ic1 Hsource_fetch Hfetch_bus) Hrun Hretired)
    as (data_txns & retired & Hsource & Hrelated & Hcache & Hicache & Hwaiting & Hmemory & Hclocked & Hexact & Hcontrols_final).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
    fetch_txns 4 raw (decode32 raw) tlb1 ic1 ram Hsize Hcoherent Hsource_fetch Hfetch_bus)) as Hcoherent_fetch.
  exists fetch_txns, data_txns, retired.
  split; [exact Hsource|]. split; [exact Hclocked|]. split; [|exact (conj Hwaiting (conj Hmemory Hcontrols_final))].
  split.
  - eapply rt_trans; [exact Hreach|].
    destruct Hclocked as [[Hschedule _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
  - split; [|exact Hexact].
    change (icache_byte_matches_ram ram (hart_icache retired)).
    now rewrite Hicache.
Qed.

Theorem scalar_exact_board_reachable_observed_ram_load_reflects `{FloatOps}
    initial_ram disk sectors sys h s step_no w (signed : bool) (imm : bv 12) rs rd
    fetched t_fetch waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let raw := encode_load w signed imm rs rd in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  (w = W8 -> signed = true) ->
  hart_wait h = false ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state (sail_mip_before_callback s), mem)
    (ST.F_Base raw) (fetched, mem) t_fetch ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  scalar_exact_board_ram_load_route sys h w signed imm rs rd fetched ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  exists fetch_txns data_txns retired,
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final retired final /\
    waiting = false /\ final_mem = mem.

Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff raw
    Hinvariant Hwidth Hwait Hactual Hpmm_m Hroute Hrun Hretired.
  destruct (scalar_exact_board_reachable_observed_ram_load_reflects_with_controls
    initial_ram disk sectors sys h s step_no w signed imm rs rd fetched t_fetch waiting final final_mem trace
    Hinvariant Hwidth Hwait Hactual Hpmm_m Hroute Hrun Hretired)
    as (fetch_txns & data_txns & retired & Hsource & Hclocked & Hnext & Hwaiting & Hmemory & _).
  exists fetch_txns, data_txns, retired.
  exact (conj Hsource (conj Hclocked (conj Hnext (conj Hwaiting Hmemory)))).
Qed.

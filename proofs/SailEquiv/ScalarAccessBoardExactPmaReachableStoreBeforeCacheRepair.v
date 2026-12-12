(** A reachable observed RAM store before repairing any cache coherence
    affected by self-modifying code.  The route and all store replay facts
    are reused from the existing reflection module. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions gmap.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamStore.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailMacroOutcome.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailBoardInputs.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import MemComposition.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardBoundaryComposition.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaReachableDataProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaActualBaseFetchMatchLean.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredNoInterrupt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaSplitStoreExecuteReflect.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_exact_board_ram_store_repair_route sys h w (imm : bv 12) rs1 rs2 : Prop :=
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let ram := sys_ram sys in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let raw := encode_store w imm rs1 rs2 in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let room := 4096 - bv_unsigned va mod 4096 in
  let single_route := fun tlb1 => forall pa walk tlb2,
    translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransOk pa tlb2) ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa in
  (forall fetch_txns tlb1 ic1,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) ->
    bus_txns_step bus fetch_txns ram ram ->
    if is_aligned va w then single_route tlb1
    else if translation_active cs eff && (room <? width_bytes_Z w) then
      scalar_exact_board_split_store_ram_base (set_tlb h tlb1) ram va room bytes
    else single_route tlb1).

Theorem scalar_exact_board_reachable_observed_ram_store_before_cache_repair `{FloatOps}
    initial_ram disk sectors sys h s step_no w (imm : bv 12) rs1 rs2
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
  let eff := effective_priv cs priv AccStore in
  let raw := encode_store w imm rs1 rs2 in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state (sail_mip_before_callback s), mem)
    (ST.F_Base raw) (fetched, mem) t_fetch ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  scalar_exact_board_ram_store_repair_route sys h w imm rs1 rs2 ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  exists fetch_txns data_txns retired final_ram,
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys final_ram) in
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired final_ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    clos_refl_trans SysState
      (fun before after => exists event, sys_step board before event after)
      (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys_final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
    waiting = false /\ final_mem = mkSailPhysicalMemory rom final_ram /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff raw
    (Hreach & Hcoherent & Hboundary) Hwait Hactual Hpmm_m Hroute Hrun Hretired.
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final
    final_mem trace Hboundary Hwait Hrun Hretired) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & _ & _ & _ & _ & Hpmm).
  destruct (scalar_exact_board_actual_base_fetch_match_lean sys h s raw fetched t_fetch
    Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (fetch_txns & tlb1 & ic1 & Hmatch & _).
  pose proof Hmatch as (Hsource_fetch & Hfetch_bus & _).
  destruct (scalar_exact_board_ram_store_reflects sys h s step_no w imm rs1 rs2
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace Hboundary Hwait Hnone
    Hmatch Hpaging Hsatp Hstatus Hlegal (Hpmm eff Hpmm_m)
    (Hroute fetch_txns tlb1 ic1 Hsource_fetch Hfetch_bus) Hrun) as (_ & Hsuccess).
  destruct (Hsuccess Hretired) as (data_txns & retired & final_ram
    & Hsource & _Hrelated & _Hcache & _Hicache & Hwaiting & Hmemory
    & _Hobserved & Hclocked & Hboundary_final & Hcontrol).
  exists fetch_txns, data_txns, retired, final_ram.
  split; [exact Hsource|].
  split; [exact Hclocked|].
  split; [|split; [exact Hboundary_final|exact (conj Hwaiting (conj Hmemory Hcontrol))]].
  eapply rt_trans; [exact Hreach|].
  destruct Hclocked as [[Hschedule _ _] _].
  exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
Qed.

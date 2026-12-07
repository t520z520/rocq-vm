(** * Replay an observed RAM STORE from a reachable exact board *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions gmap.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import RamChunks ScalarAccessWriteRangeServedPageFault
  ScalarAccessRamTraceICacheCoherence ScalarAccessRamStoreICacheValues SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PCBridge ClockBridge
  SeqMacroOutcome IrqEquivUpdateFull MemComposition BoundaryOutcomeAgreement
  ScalarAccessPointerMask ScalarAccessBoardControls ICacheBoundary ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaRamStore ScalarAccessBoardExactPmaSplitStoreExecuteReflect.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_exact_board_ram_store_route sys h w (imm : bv 12) rs1 rs2 : Prop :=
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

Definition scalar_exact_board_ram_store_cache_policy : Type :=
  SysState -> HartState -> AccessWidth -> bv 12 -> reg_id -> reg_id -> Prop.

Definition scalar_exact_board_ram_store_cache_condition `{FloatOps}
    (post : ICacheState -> list BusTxn -> RamState -> RamState -> Prop)
    : scalar_exact_board_ram_store_cache_policy :=
  fun sys h w imm rs1 rs2 =>
    let board := sail_rva20s64_board_config 0x80000000 in
    let cfg := board_to_platform_cfg board 0 in
    let irqs := derive_irqs board sys 0 in
    let mtime := clint_mtime (sys_clint sys) in
    let ram := sys_ram sys in
    let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
    let raw := encode_store w imm rs1 rs2 in
    forall fetch_txns tlb1 ic1,
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) ->
      bus_txns_step bus fetch_txns ram ram ->
      forall data_txns retired final_ram,
        hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
          (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired final_ram ->
        post ic1 data_txns ram final_ram.

Definition scalar_exact_board_ram_store_icache_disjoint `{FloatOps}
    sys h w (imm : bv 12) rs1 rs2 : Prop :=
  scalar_exact_board_ram_store_cache_condition (fun ic1 data_txns _ _ =>
    Forall (fun txn : BusTxn =>
      forall addr width,
        bus_req_write_range (fst txn) = Some (addr, width) ->
        forall pa b, ic1 !! pa = Some b ->
          bv_unsigned pa < bv_unsigned addr \/ bv_unsigned addr + width <= bv_unsigned pa)
      data_txns) sys h w imm rs1 rs2.

Definition scalar_exact_board_ram_store_icache_compatible `{FloatOps}
    sys h w (imm : bv 12) rs1 rs2 : Prop :=
  scalar_exact_board_ram_store_cache_condition (fun ic1 data_txns _ _ =>
    Forall (scalar_ram_store_txn_icache_compatible ic1) data_txns) sys h w imm rs1 rs2.

Definition scalar_exact_board_ram_store_icache_preserved `{FloatOps}
    sys h w (imm : bv 12) rs1 rs2 : Prop :=
  let board := sail_rva20s64_board_config 0x80000000 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  scalar_exact_board_ram_store_cache_condition (fun ic1 data_txns ram final_ram =>
    bus_txns_step bus data_txns ram final_ram ->
    icache_byte_matches_ram ram ic1 ->
    icache_byte_matches_ram final_ram ic1) sys h w imm rs1 rs2.

Definition scalar_exact_board_ram_store_cache_policy_sound `{FloatOps}
    (policy : scalar_exact_board_ram_store_cache_policy) : Prop :=
  forall sys h w imm rs1 rs2,
    policy sys h w imm rs1 rs2 ->
    scalar_exact_board_ram_store_icache_preserved sys h w imm rs1 rs2.

Lemma scalar_exact_board_ram_store_icache_disjoint_sound `{FloatOps} :
  scalar_exact_board_ram_store_cache_policy_sound scalar_exact_board_ram_store_icache_disjoint.
Proof.
  intros sys h w imm rs1 rs2 Havoid fetch_txns tlb1 ic1 Hfetch Hfetch_bus
    data_txns retired final_ram Hsource Hdata_bus Hcoherent.
  pose proof (Havoid fetch_txns tlb1 ic1 Hfetch Hfetch_bus data_txns retired final_ram Hsource)
    as Hwrites.
  eapply scalar_ram_bus_txns_preserve_icache_from_disjoint_intervals;
    [|exact Hdata_bus|exact Hcoherent|exact Hwrites].
  change (4294967296 < 18446744073709551616). lia.
Qed.

Lemma scalar_exact_board_ram_store_icache_compatible_sound `{FloatOps} :
  scalar_exact_board_ram_store_cache_policy_sound scalar_exact_board_ram_store_icache_compatible.
Proof.
  intros sys h w imm rs1 rs2 Haccept fetch_txns tlb1 ic1 Hfetch Hfetch_bus
    data_txns retired final_ram Hsource Hdata_bus Hcoherent.
  exact (scalar_ram_store_txns_preserve_icache_from_values _ _ _ _ _ _ Hdata_bus Hcoherent
    (Haccept fetch_txns tlb1 ic1 Hfetch Hfetch_bus data_txns retired final_ram Hsource)).
Qed.

Theorem scalar_exact_board_reachable_observed_ram_store_reflects_with_cache_preservation `{FloatOps}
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
  scalar_exact_board_ram_store_route sys h w imm rs1 rs2 ->
  scalar_exact_board_ram_store_icache_preserved sys h w imm rs1 rs2 ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  exists fetch_txns data_txns retired final_ram,
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys final_ram) in
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired final_ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final retired final /\
    waiting = false /\ final_mem = mkSailPhysicalMemory rom final_ram /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff raw
    (Hreach & Hcoherent & Hboundary) Hwait Hactual Hpmm_m Hroute Hpreserve Hrun Hretired.
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final
    final_mem trace Hboundary Hwait Hrun Hretired) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & _ & _ & _ & _ & Hpmm).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched t_fetch
    Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (fetch_txns & tlb1 & ic1 & Hmatch & _).
  pose proof Hmatch as (Hsource_fetch & Hfetch_bus & _).
  destruct (scalar_exact_board_ram_store_reflects sys h s step_no w imm rs1 rs2
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace Hboundary Hwait Hnone
    Hmatch Hpaging Hsatp Hstatus Hlegal (Hpmm eff Hpmm_m)
    (Hroute fetch_txns tlb1 ic1 Hsource_fetch Hfetch_bus) Hrun) as (_ & Hsuccess).
  destruct (Hsuccess Hretired) as (data_txns & retired & final_ram
    & Hsource & Hrelated & Hcache & Hicache & Hwaiting & Hmemory & _ & Hclocked & Hexact & Hcontrol).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
    fetch_txns 4 raw (decode32 raw) tlb1 ic1 ram Hsize Hcoherent Hsource_fetch Hfetch_bus)) as Hcoherent_fetch.
  assert (Hwhole : bus_txns_step bus (fetch_txns ++ data_txns) ram final_ram).
  { inversion Hsource; subst. eapply bus_txns_step_append; eassumption. }
  pose proof (ram_bus_txns_step_split (vb_ram_base board) (vb_ram_size board)
    fetch_txns data_txns ram ram final_ram Hfetch_bus Hwhole) as Hdata_bus.
  pose proof (Hpreserve fetch_txns tlb1 ic1 Hsource_fetch Hfetch_bus
    data_txns retired final_ram Hsource Hdata_bus Hcoherent_fetch) as Hcoherent_final.
  exists fetch_txns, data_txns, retired, final_ram.
  split; [exact Hsource|]. split; [exact Hclocked|]. split; [|exact (conj Hwaiting (conj Hmemory Hcontrol))].
  split.
  - eapply rt_trans; [exact Hreach|].
    destruct Hclocked as [[Hschedule _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
  - split; [|exact Hexact].
    change (icache_byte_matches_ram final_ram (hart_icache retired)).
    now rewrite Hicache.
Qed.

Theorem scalar_exact_board_reachable_observed_ram_store_reflects `{FloatOps}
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
  scalar_exact_board_ram_store_route sys h w imm rs1 rs2 ->
  scalar_exact_board_ram_store_icache_disjoint sys h w imm rs1 rs2 ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  exists fetch_txns data_txns retired final_ram,
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys final_ram) in
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired final_ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final retired final /\
    waiting = false /\ final_mem = mkSailPhysicalMemory rom final_ram /\
    scalar_board_controls_preserved s final.

Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff raw
    Hinvariant Hwait Hactual Hpmm Hroute Hcache Hrun Hretired.
  exact (scalar_exact_board_reachable_observed_ram_store_reflects_with_cache_preservation
    initial_ram disk sectors sys h s step_no w imm rs1 rs2
    fetched t_fetch waiting final final_mem trace Hinvariant Hwait Hactual Hpmm Hroute
    (scalar_exact_board_ram_store_icache_disjoint_sound sys h w imm rs1 rs2 Hcache) Hrun Hretired).
Qed.

Theorem scalar_exact_board_reachable_observed_ram_store_reflects_with_cache_values `{FloatOps}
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
  scalar_exact_board_ram_store_route sys h w imm rs1 rs2 ->
  scalar_exact_board_ram_store_icache_compatible sys h w imm rs1 rs2 ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  exists fetch_txns data_txns retired final_ram,
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys final_ram) in
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired final_ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final retired final /\
    waiting = false /\ final_mem = mkSailPhysicalMemory rom final_ram /\
    scalar_board_controls_preserved s final.

Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff raw
    Hinvariant Hwait Hactual Hpmm Hroute Hcache Hrun Hretired.
  exact (scalar_exact_board_reachable_observed_ram_store_reflects_with_cache_preservation
    initial_ram disk sectors sys h s step_no w imm rs1 rs2
    fetched t_fetch waiting final final_mem trace Hinvariant Hwait Hactual Hpmm Hroute
    (scalar_exact_board_ram_store_icache_compatible_sound sys h w imm rs1 rs2 Hcache) Hrun Hretired).
Qed.

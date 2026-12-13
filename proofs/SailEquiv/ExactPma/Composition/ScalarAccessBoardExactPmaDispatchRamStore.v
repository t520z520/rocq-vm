(** * Reachable exact-PMA dispatch for an aligned RAM STORE *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode Sv39 FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull
  SeqMacroOutcome BoundaryOutcomeAgreement ICacheBoundary RamChunks StoreBuffer
  MemComposition ScalarAccessStoreRawDecode ScalarAccessPointerMask
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaAlignedStoreReplay ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_reachable_aligned_ram_store `{FloatOps}
    initial_ram disk sectors sys h s step_no txns raw w rs1 rs2 delta tlb ic pa tlb_data walk fetched t_fetch :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let ram := sys_ram sys in
  let va := bv_add (read_xreg h rs1) delta in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let drains := scalar_drain_txns (sbuf_enqueue_bytes_aux pa bytes) in
  let final_ram := mem_write_bytes ram pa bytes in
  let h_final := set_sbuf (retire_to (set_icache (set_tlb h tlb_data) ic)
    (bv_add_Z (hart_pc h) 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys final_ram) in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
  decode32 raw = Some (I_Store w rs1 rs2 delta) ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    (sys_rom sys) ram txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  icache_byte_matches_ram ram (hart_icache h) ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
  bus_txns_step bus walk ram ram ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  (forall addr b, ic !! addr = Some b ->
    bv_unsigned addr < bv_unsigned pa \/
    bv_unsigned pa + width_bytes_Z w <= bv_unsigned addr) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation HRetired ((txns ++ walk) ++ drains)) h_final final_ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final
      (mkSailPhysicalMemory (sys_rom sys) final_ram) trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final).
Proof.
  intros cs priv eff ram va bytes drains final_ram h_final sys_final mem handle
    Hreach Hboundary Hwait Hnone Hop Hdecode Hfetch Hcoherent Hpmm_m
    Halign Htranslate Hwalk Hpmp Hrange Hdisjoint.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & _ & _ & _ & _ & Hpmm).
  destruct (scalar_store_raw_decode raw w rs1 rs2 delta Hop Hdecode) as (imm & Hraw & Hdelta).
  subst raw delta.
  pose proof Hfetch as (Hsource & Hbus & _).
  pose proof (scalar_exact_board_fetch_trace_success h ram txns _ Hsource Hbus) as Htrace.
  destruct (scalar_exact_board_aligned_ram_store_from_fetch sys h s step_no
    w imm rs1 rs2 tlb ic pa tlb_data txns walk fetched t_fetch Hboundary Hwait Hnone Htrace Hfetch
    Hpaging Hsatp Hstatus Hlegal (Hpmm eff Hpmm_m) Halign Htranslate Hwalk Hpmp Hrange)
    as (final & trace & Hmain & Hrun & Houtcome & Hclocked & Hexact & Hicache).
  exists final, trace.
  exact (conj Hmain (conj Hrun (conj Houtcome (conj Hclocked (conj Hexact
    (Hicache Hcoherent Hdisjoint)))))).
Qed.

(** The data route and the write interval refer to the direct TLB and
    instruction cache produced by the reflected source fetch. *)
Theorem scalar_exact_board_ram_store_actual_sampled_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no raw w rs1 rs2 delta fetched t_fetch :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let ram := sys_ram sys in
  let va := bv_add (read_xreg h rs1) delta in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
  decode32 raw = Some (I_Store w rs1 rs2 delta) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state (sail_mip_before_callback s), mem)
    (ST.F_Base raw) (fetched, mem) t_fetch ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  is_aligned va w = true ->
  (forall txns tlb ic,
    fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
    bus_txns_step bus txns ram ram ->
    exists walk pa tlb_data,
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) /\
      bus_txns_step bus walk ram ram /\
      pmp_check (csr_pmp cs) eff pa w AccStore = true /\
      range_contains (vb_ram_base board) (vb_ram_size board) pa w = true /\
      (forall addr b, ic !! addr = Some b ->
        bv_unsigned addr < bv_unsigned pa \/
        bv_unsigned pa + width_bytes_Z w <= bv_unsigned addr)) ->
  exists txns walk pa tlb_data ic final trace,
    let drains := scalar_drain_txns (sbuf_enqueue_bytes_aux pa bytes) in
    let final_ram := mem_write_bytes ram pa bytes in
    let h_final := set_sbuf (retire_to (set_icache (set_tlb h tlb_data) ic)
      (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys final_ram) in
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation HRetired ((txns ++ walk) ++ drains)) h_final final_ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final
      (mkSailPhysicalMemory (sys_rom sys) final_ram) trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final).
Proof.
  intros cs priv eff ram va bytes mem handle
    Hreach Hboundary Hwait Hnone Hop Hdecode Hcoherent Hactual Hpmm Halign Hroute.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched t_fetch
    Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (txns & tlb & ic & Hmatch & _).
  pose proof Hmatch as (Hsource & Hbus & _).
  destruct (Hroute txns tlb ic Hsource Hbus) as (walk & pa & tlb_data & Htranslate & Hwalk
    & Hpmp & Hrange & Hdisjoint).
  destruct (scalar_exact_board_reachable_aligned_ram_store initial_ram disk sectors
    sys h s step_no txns raw w rs1 rs2 delta tlb ic pa tlb_data walk fetched t_fetch Hreach
    Hboundary Hwait Hnone Hop Hdecode Hmatch Hcoherent Hpmm Halign Htranslate Hwalk Hpmp Hrange Hdisjoint)
    as (final & trace & Hmain & Hrun & Houtcome & Hclocked & Hexact & Hicache).
  exists txns, walk, pa, tlb_data, ic, final, trace.
  exact (conj Hmain (conj Hrun (conj Houtcome (conj Hclocked (conj Hexact Hicache))))).
Qed.

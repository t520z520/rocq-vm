(** * Choose a compressed split LOAD's faulting page from the served source outcome *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus RamChunks ScalarAccessWriteRangeServedPageFault
  ScalarAccessSourceLoadDeterminism ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaObservedCompressedTrapFetch
  ScalarAccessRvcOrdinaryLoadDecode ScalarAccessRvcOrdinaryLoadDecodeInverse
  ScalarAccessBoardExactPmaCompressedLoadRamExecutionReflect
  ScalarAccessBoardExactPmaCompressedSplitLoadPageFaultRoute
  ScalarAccessBoardExactPmaCompressedSplitLoadLowTranslationTrap
  ScalarAccessBoardExactPmaCompressedSplitLoadHighTranslationTrap.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_compressed_split_load_page_fault_policy sys h (half : word16) tlb : Prop :=
  let encoding := rvc_ordinary_load_encoding half in
  let w := rvc_load_width encoding in
  let va := bv_add (read_xreg h (rvc_load_base encoding)) (sext64 (rvc_load_offset encoding)) in
  let ram := sys_ram sys in
  let cs := hart_csr h in
  let priv := hart_priv h in
  (exists w' signed rd rs offset, decode16 half = Some (I_Load w' signed rd rs offset)) /\
  exists first data_txns target data_tlb,
    scalar_compressed_load_split_start h va w = Some first /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_txns
      (LoadFault ExcLoadPageFault target data_tlb) /\
    bus_txns_step bus data_txns ram ram.

Local Lemma compressed_split_page_fault_macro_bus `{FloatOps} h ram observation h' ram' irqs mtime :
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram observation h' ram' ->
  bus_txns_step bus (macro_bus_trace observation) ram ram'.
Proof. destruct 1. cbn. eapply bus_txns_step_append; eassumption. Qed.

Theorem scalar_exact_board_reachable_observed_compressed_split_load_page_fault `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address
    execution info :
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (execution, info))) ->
  ST.instr_info_compressed info = true ->
  (forall half fetch_txns tlb ic,
    ST.instr_info_instbits info = bv_zero_extend 32 half ->
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
    bus_txns_step bus fetch_txns ram ram ->
    scalar_exact_board_compressed_split_load_page_fault_policy sys h half tlb) ->
  exists half fetch_txns tlb ic data_txns target data_tlb,
    let htrap := apply_trap (set_icache (set_tlb h data_tlb) ic) false
      (exception_code ExcLoadPageFault) target in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    let encoding := rvc_ordinary_load_encoding half in
    let w := rvc_load_width encoding in
    let rs := rvc_load_base encoding in
    let rd := rvc_load_destination encoding in
    let imm := sext64 (rvc_load_offset encoding) in
    let va := bv_add (read_xreg h rs) imm in
    ST.instr_info_instbits info = bv_zero_extend 32 half /\
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 2 (zext32 half) (Some (I_Load w true rd rs imm)) tlb ic) /\
    HTrap false cause trap_address = HTrap false (exception_code ExcLoadPageFault) target /\
    load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) [] tlb
      va w data_txns (LoadFault ExcLoadPageFault target data_tlb) /\
    hart_tlb htrap = data_tlb /\ hart_icache htrap = ic /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns)) htrap ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final htrap final /\
    waiting = false /\ final_mem = mem /\ scalar_board_controls_preserved s final.
Proof.
  intros ram mem initial irqs mtime Hinvariant Hmacro Hobserve Htyped Hcompressed Hpolicy.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address execution info
    Hinvariant Hmacro Hobserve Htyped Hcompressed)
    as (_ & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & _).
  pose proof Hmatch as (Hraw_fetch & Hfetch_bus & _).
  destruct (Hpolicy half fetch_txns tlb ic Hbits Hraw_fetch Hfetch_bus)
    as ((w_source & signed & rd_source & rs_source & imm_source & Hdecode) &
      first & data_txns & target & data_tlb & Hgeometry & Hload & Hbus).
  pose proof (rvc_ordinary_load_bits_from_source_decode half w_source signed rd_source rs_source
    imm_source Hdecode) as Hform.
  set (encoding := rvc_ordinary_load_encoding half).
  set (w := rvc_load_width encoding).
  set (va := bv_add (read_xreg h (rvc_load_base encoding)) (sext64 (rvc_load_offset encoding))).
  set (va_high := @add_vec_int 64 va first).
  destruct (scalar_exact_board_compressed_split_load_page_fault_routes_from_source
    (set_tlb h tlb) ram va w first data_txns target data_tlb Hgeometry Hload Hbus)
    as [(walk & Hwalk & Hwalk_bus & Htrace & Htarget & Htlb) |
        (pa_low & mid_tlb & walk_low & reads_source & walk_high & Hlow & Hlow_bus & Hallowed &
          Hrange & Hhigh & Hhigh_bus & Htrace & Htarget & Htlb)].
  - subst data_txns target data_tlb.
    destruct (scalar_exact_board_split_compressed_load_low_translation_trap_reflects
      initial_ram disk sectors sys h s step_no half tlb ic fetch_txns fetched t_fetch
      waiting final final_mem trace cause trap_address first walk ExcLoadPageFault
      Hinvariant Hform Hmatch Hgeometry Hwalk Hwalk_bus Hmacro Hobserve)
      as (exception & reported & t_walk & t_active & Hlabel & Hfetch & _ & _ & _ & _ &
        Htrap_tlb & Hic & Hsource & Hwaiting & Hmemory & Hclock & Hnext & Hcontrols).
    exists half, fetch_txns, tlb, ic, walk, va, tlb.
    refine (conj Hbits (conj Hfetch (conj Hlabel (conj Hload (conj Htrap_tlb (conj Hic
      (conj _ (conj Hclock (conj Hnext (conj Hwaiting (conj Hmemory Hcontrols))))))))))).
    rewrite Hlabel. exact Hsource.
  - subst target data_tlb.
    destruct (scalar_exact_board_split_compressed_load_high_translation_trap_reflects
      initial_ram disk sectors sys h s step_no half tlb ic fetch_txns fetched t_fetch
      waiting final final_mem trace cause trap_address first walk_low pa_low mid_tlb walk_high
      ExcLoadPageFault Hinvariant Hform Hmatch Hgeometry Hlow Hlow_bus
      Hallowed Hrange Hhigh Hhigh_bus Hmacro Hobserve)
      as (mid & exception & reported & reads_low & t_low & t_high & t_active & Hlabel & Hfetch &
        _ & _ & _ & _ & _ & Hactual_load & Htrap_tlb & Hic & Hsource & Hwaiting & Hmemory &
        Hclock & Hnext & Hcontrols).
    set (actual_data := (walk_low ++ reads_low) ++ walk_high).
    pose proof (compressed_split_page_fault_macro_bus _ _ _ _ _ _ _ Hsource) as Hwhole_bus.
    change (bus_txns_step bus (fetch_txns ++ actual_data) ram ram) in Hwhole_bus.
    pose proof (ram_bus_txns_step_split (vb_ram_base board) (vb_ram_size board)
      fetch_txns actual_data ram ram ram Hfetch_bus Hwhole_bus) as Hactual_bus.
    pose proof Hinvariant as (_ & _ & Hboundary).
    rewrite (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) in Hactual_load.
    destruct (scalar_direct_load_ram_outcome_deterministic (vb_ram_base board) (vb_ram_size board)
      ram cfg (hart_csr h) (hart_priv h) [] tlb va w actual_data data_txns
      (LoadFault ExcLoadPageFault va_high mid_tlb) (LoadFault ExcLoadPageFault va_high mid_tlb)
      ram ram Hactual_load Hload Hactual_bus Hbus) as (Hsame & _).
    cbn beta zeta in Hsource. fold actual_data in Hsource.
    rewrite Hsame in Hsource.
    exists half, fetch_txns, tlb, ic, data_txns, va_high, mid_tlb.
    refine (conj Hbits (conj Hfetch (conj Hlabel (conj Hload (conj Htrap_tlb (conj Hic
      (conj _ (conj Hclock (conj Hnext (conj Hwaiting (conj Hmemory Hcontrols))))))))))).
    rewrite Hlabel. exact Hsource.
Qed.

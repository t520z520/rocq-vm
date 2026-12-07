(** * Recover a split compressed STORE trap after the low fragment commits *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge ICacheBoundary
  StoreBuffer MemComposition ScalarAccessPointerMask ScalarAccessBoardControls
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaObservedCompressedTrapFetch
  ScalarAccessRvcOrdinaryStoreDecode ScalarAccessRvcOrdinaryStoreDecodeInverse
  ScalarAccessBoardExactPmaCompressedSplitStoreLowTranslationTrap
  ScalarAccessBoardExactPmaCompressedSplitStoreHighTranslationTrap.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_compressed_split_store_high_translation_route sys h (half : word16) tlb (ic : ICacheState) : Prop :=
  let encoding := rvc_ordinary_store_encoding half in
  let w := rvc_store_width encoding in
  let va := bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding)) in
  let bytes := word_to_le_bytes w (read_xreg h (rvc_store_data_register encoding)) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let ram := sys_ram sys in
  (exists width rs1 rs2 offset, decode16 half = Some (I_Store width rs1 rs2 offset)) /\
  exists first pa_low mid_tlb exc walk_low walk_high,
    let va_high := @add_vec_int 64 va first in
    let len_low := Z.to_nat first in
    let low_bytes := firstn len_low bytes in
    let mid_ram := mem_write_bytes ram pa_low low_bytes in
    scalar_compressed_store_split_start h va w = Some first /\
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
    bus_txns_step bus walk_low ram ram /\
    translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransFault exc) /\
    bus_txns_step bus walk_high mid_ram mid_ram /\
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len_low pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len_low = true /\
    (forall addr byte, ic !! addr = Some byte ->
      bv_unsigned addr < bv_unsigned pa_low \/ bv_unsigned pa_low + first <= bv_unsigned addr).

Theorem scalar_exact_board_reachable_observed_compressed_split_store_high_translation_trap
    `{FloatOps} initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address
    execution info :
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let eff := effective_priv (hart_csr h) (hart_priv h) AccStore in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (execution, info))) ->
  ST.instr_info_compressed info = true ->
  (forall half fetch_txns tlb ic,
    ST.instr_info_instbits info = bv_zero_extend 32 half ->
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
    bus_txns_step bus fetch_txns ram ram ->
    scalar_exact_board_compressed_split_store_high_translation_route sys h half tlb ic) ->
  exists htrap sys_final txns,
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) txns) htrap (sys_ram sys_final) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final htrap final /\
    waiting = false /\
    final_mem = mkSailPhysicalMemory (sys_rom sys_final) (sys_ram sys_final) /\
    scalar_board_controls_preserved s final.
Proof.
  intros ram mem initial eff Hinvariant Hpmm_m Hactual Hobserve Htyped Hcompressed Hroute.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address execution info
    Hinvariant Hactual Hobserve Htyped Hcompressed)
    as (Hwait & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & _).
  pose proof Hmatch as (Hfetch & Hfetch_bus & _ & _ & _).
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hfetch Hfetch_bus) as Hfetch_ok.
  destruct (Hroute half fetch_txns tlb ic Hbits Hfetch Hfetch_bus)
    as ((width & rs1 & rs2 & offset & Hdecode) & first & pa_low & mid_tlb & exc & walk_low & walk_high
      & Hgeometry & Hlow & Hwalk_low & Hhigh & Hwalk_high & Hallow & Hrange & Hdisjoint).
  pose proof (rvc_ordinary_store_bits_from_source_decode half width rs1 rs2 offset Hdecode) as Hform.
  set (encoding := rvc_ordinary_store_encoding half).
  set (w := rvc_store_width encoding).
  set (va := bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding))).
  set (va_high := @add_vec_int 64 va first).
  assert (Hmisaligned : is_aligned va w = false).
  { change (scalar_compressed_store_split_start h va w = Some first) in Hgeometry.
    unfold scalar_compressed_store_split_start in Hgeometry. cbv beta zeta in Hgeometry.
    destruct (is_aligned va w); [discriminate Hgeometry|reflexivity]. }
  destruct (scalar_compressed_store_split_geometry h va w first Hgeometry)
    as (Hpaged & Hwidth & Hsplit).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no
    waiting final final_mem trace cause trap_address Hboundary Hwait Hactual Hobserve) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct (scalar_exact_board_compressed_split_store_high_translation_trap_reflects
    initial_ram disk sectors sys h s step_no half tlb ic pa_low mid_tlb first exc
    fetch_txns walk_low walk_high fetched t_fetch waiting final final_mem trace cause trap_address
    Hinvariant Hform Hwait Hnone Hfetch_ok Hmatch Hpaging Hsatp Hstatus Hlegal
    (Hpmm eff Hpmm_m) Hmisaligned Hwidth Hsplit Hpaged Hlow Hhigh Hwalk_low Hwalk_high Hallow Hrange
    Hepc Hsd (fun _ => Hgva) (Hvec (exception_code exc)) Hactual Hobserve)
    as (Hlabel & Hwaiting & Hmemory & _ & Hsource & Hclock & Hrelated & Hcontrols & Hcache).
  set (low_bytes := firstn (Z.to_nat first) (word_to_le_bytes w (read_xreg h (rvc_store_data_register encoding)))).
  set (ram' := mem_write_bytes ram pa_low low_bytes).
  set (txns := walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) ++ walk_high).
  set (htrap := apply_trap (set_icache (set_tlb h mid_tlb) ic) false (exception_code exc) va_high).
  set (sys' := scalar_source_board_tick (scalar_source_board htrap sys ram')).
  exists htrap, sys', (fetch_txns ++ txns).
  split; [rewrite Hlabel; exact Hsource|]. split; [exact Hclock|].
  split; [|exact (conj Hwaiting (conj Hmemory Hcontrols))].
  split.
  - eapply rt_trans; [exact Hreach|].
    destruct Hclock as [[Hschedule _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
  - exact (conj (Hcache Hcoherent Hdisjoint) Hrelated).
Qed.

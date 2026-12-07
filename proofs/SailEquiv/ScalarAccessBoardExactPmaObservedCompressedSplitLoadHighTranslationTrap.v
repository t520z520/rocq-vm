(** * Recover a served high translation trap of a split compressed LOAD from the typed observation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge IrqEquivUpdateFull
  JumpAlignment ScalarAccessPointerMask ScalarAccessCounterGates ScalarAccessBoardControls
  ScalarAccessSourceTranslationDeterminism ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaObservedCompressedTrapFetch ScalarAccessRvcOrdinaryLoadDecode
  ScalarAccessRvcOrdinaryLoadDecodeInverse ScalarAccessBoardExactPmaCompressedLoadRamExecutionReflect
  ScalarAccessBoardExactPmaCompressedSplitLoadHighTranslationTrap.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_split_compressed_load_high_translation_route sys h (half : word16) tlb : Prop :=
  let encoding := rvc_ordinary_load_encoding half in
  let w := rvc_load_width encoding in
  let va := bv_add (read_xreg h (rvc_load_base encoding)) (sext64 (rvc_load_offset encoding)) in
  let ram := sys_ram sys in
  let cs := hart_csr h in
  let priv := hart_priv h in
  (exists w' signed rd rs imm, decode16 half = Some (I_Load w' signed rd rs imm)) /\
  exists first walk_low pa_low mid_tlb walk_high exc,
    let va_high := @add_vec_int 64 va first in
    scalar_compressed_load_split_start h va w = Some first /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
    bus_txns_step bus walk_low ram ram /\
    scalar_first_denied
      (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad
        pa_low (Z.to_nat first) pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low
      (Z.to_nat first) = true /\
    translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransFault exc) /\
    bus_txns_step bus walk_high ram ram.

Theorem scalar_exact_board_reachable_observed_compressed_split_load_high_translation_traps `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address
    execution info :
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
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
    scalar_exact_board_split_compressed_load_high_translation_route sys h half tlb) ->
  exists half fetch_txns tlb ic first walk_low reads_low walk_high mid_tlb exc,
    let encoding := rvc_ordinary_load_encoding half in
    let w := rvc_load_width encoding in
    let rd := rvc_load_destination encoding in
    let rs := rvc_load_base encoding in
    let imm := sext64 (rvc_load_offset encoding) in
    let va := bv_add (read_xreg h rs) imm in
    let va_high := @add_vec_int 64 va first in
    let h_data := set_tlb (set_icache (set_tlb h tlb) ic) mid_tlb in
    let htrap := apply_trap h_data false (exception_code exc) va_high in
    let data_txns := (walk_low ++ reads_low) ++ walk_high in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    let decoded := I_Load w true rd rs imm in
    ST.instr_info_instbits info = bv_zero_extend 32 half /\
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (Some decoded) tlb ic) /\
    HTrap false cause trap_address = HTrap false (exception_code exc) va_high /\
    load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) (hart_sbuf h) tlb
      va w data_txns (LoadFault exc va_high mid_tlb) /\
    translate_addr_direct cfg (hart_csr h) mid_tlb (hart_priv h) AccLoad
      va_high walk_high (TransFault exc) /\
    bus_txns_step bus walk_high ram ram /\
    hart_tlb htrap = mid_tlb /\ hart_icache htrap = ic /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns)) htrap ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final htrap final /\
    waiting = false /\ final_mem = mem /\ scalar_board_controls_preserved s final.
Proof.
  intros ram mem initial Hinvariant Hmacro Hobserve Htyped Hcompressed Hroute.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address execution info
    Hinvariant Hmacro Hobserve Htyped Hcompressed)
    as (_ & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & _).
  pose proof Hmatch as (Hraw_fetch & Hfetch_bus & _ & _ & Hfetched & Hfetch_cache & Hfetch_frame).
  destruct (Hroute half fetch_txns tlb ic Hbits Hraw_fetch Hfetch_bus)
    as ((w_source & signed & rd_source & rs_source & imm_source & Hdecode) &
      first & walk_low & pa_low & mid_tlb & walk_high & exc & Hgeometry & Htranslate_low &
      Hwalk_low & Hallow_low & Hrange_low & Htranslate_high & Hwalk_high).
  pose proof (rvc_ordinary_load_bits_from_source_decode half w_source signed rd_source rs_source
    imm_source Hdecode) as Hform.
  destruct (scalar_exact_board_split_compressed_load_high_translation_trap_reflects
    initial_ram disk sectors sys h s step_no half tlb ic fetch_txns fetched t_fetch
    waiting final final_mem trace cause trap_address first walk_low pa_low mid_tlb walk_high exc
    Hinvariant Hform Hmatch Hgeometry Htranslate_low Hwalk_low Hallow_low Hrange_low
    Htranslate_high Hwalk_high Hmacro Hobserve)
    as (mid & exception & reported & reads_low & t_low & t_high & t_active & Hlabel & Hfetch &
      _ & _ & _ & _ & _ & Hload & Htlb & Hic & Hsource & Hwaiting & Hmemory &
      Hclocked & Hexact & Hcontrols).
  exists half, fetch_txns, tlb, ic, first, walk_low, reads_low, walk_high, mid_tlb, exc.
  refine (conj Hbits (conj Hfetch (conj Hlabel (conj Hload (conj Htranslate_high
    (conj Hwalk_high (conj Htlb (conj Hic (conj _ (conj Hclocked (conj Hexact
      (conj Hwaiting (conj Hmemory Hcontrols))))))))))))).
  rewrite Hlabel. exact Hsource.
Qed.

(** * Recover a served singleton misaligned compressed LOAD translation trap from the typed observation *)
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
  ScalarAccessBoardExactPmaCompressedSingletonLoadTranslationTrap.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_singleton_misaligned_compressed_load_translation_route sys h (half : word16) tlb : Prop :=
  let encoding := rvc_ordinary_load_encoding half in
  let w := rvc_load_width encoding in
  let va := bv_add (read_xreg h (rvc_load_base encoding)) (sext64 (rvc_load_offset encoding)) in
  let ram := sys_ram sys in
  let cs := hart_csr h in
  let priv := hart_priv h in
  (exists w' signed rd rs imm, decode16 half = Some (I_Load w' signed rd rs imm)) /\
  is_aligned va w = false /\
  scalar_compressed_load_split_start h va w = None /\
  exists exc walk,
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransFault exc) /\
    bus_txns_step bus walk ram ram.

Theorem scalar_exact_board_reachable_observed_compressed_singleton_load_translation_traps `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address
    execution info :
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let eff := effective_priv (hart_csr h) (hart_priv h) AccLoad in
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
    scalar_exact_board_singleton_misaligned_compressed_load_translation_route sys h half tlb) ->
  exists half fetch_txns tlb ic walk exc,
    let encoding := rvc_ordinary_load_encoding half in
    let w := rvc_load_width encoding in
    let rd := rvc_load_destination encoding in
    let rs := rvc_load_base encoding in
    let imm := sext64 (rvc_load_offset encoding) in
    let va := bv_add (read_xreg h rs) imm in
    let htrap := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code exc) va in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    let decoded := I_Load w true rd rs imm in
    ST.instr_info_instbits info = bv_zero_extend 32 half /\
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (Some decoded) tlb ic) /\
    HTrap false cause trap_address = HTrap false (exception_code exc) va /\
    translate_addr_direct cfg (hart_csr h) tlb (hart_priv h) AccLoad va walk (TransFault exc) /\
    bus_txns_step bus walk ram ram /\
    hart_tlb htrap = tlb /\ hart_icache htrap = ic /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ walk)) htrap ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final htrap final /\
    waiting = false /\ final_mem = mem /\ scalar_board_controls_preserved s final.
Proof.
  intros ram mem initial eff Hinvariant Hpmm Hmacro Hobserve Htyped Hcompressed Hroute.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address execution info
    Hinvariant Hmacro Hobserve Htyped Hcompressed)
    as (_ & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & _).
  pose proof Hmatch as (Hraw_fetch & Hfetch_bus & _ & _ & Hfetched & Hfetch_cache & Hfetch_frame).
  destruct (Hroute half fetch_txns tlb ic Hbits Hraw_fetch Hfetch_bus)
    as ((w_source & signed & rd_source & rs_source & imm_source & Hdecode) &
      Hmisaligned & Hgeometry & exc & walk & Htranslate & Hwalk).
  pose proof (rvc_ordinary_load_bits_from_source_decode half w_source signed rd_source rs_source
    imm_source Hdecode) as Hform.
  destruct (scalar_exact_board_singleton_misaligned_compressed_load_translation_trap_reflects
    initial_ram disk sectors sys h s step_no half tlb ic fetch_txns fetched t_fetch
    waiting final final_mem trace cause trap_address walk exc
    Hinvariant Hform Hmatch Hpmm Hmisaligned Hgeometry Htranslate Hwalk Hmacro Hobserve)
    as (exception & reported & t_translate & t_active & Hlabel & Hfetch &
      _ & _ & _ & _ & _ & Htlb & Hic & Hsource & Hwaiting & Hmemory &
      Hclocked & Hexact & Hcontrols).
  exists half, fetch_txns, tlb, ic, walk, exc.
  refine (conj Hbits (conj Hfetch (conj Hlabel (conj Htranslate (conj Hwalk (conj Htlb
    (conj Hic (conj _ (conj Hclocked (conj Hexact
      (conj Hwaiting (conj Hmemory Hcontrols)))))))))))).
  rewrite Hlabel. exact Hsource.
Qed.

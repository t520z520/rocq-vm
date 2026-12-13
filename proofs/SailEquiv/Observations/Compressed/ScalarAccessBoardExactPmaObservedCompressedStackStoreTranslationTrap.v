(** * Recover a served aligned C.SWSP and C.SDSP translation trap from the typed observation *)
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
  ScalarAccessPointerMask ScalarAccessBoardControls ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaObservedCompressedTrapFetch ScalarAccessRvcStackWordMemoryDecode
  ScalarAccessRvcStackDoublewordMemoryDecode
  ScalarAccessBoardExactPmaCompressedStackStoreTranslationTrap.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_aligned_compressed_stack_store_translation_route sys h (half : word16) tlb : Prop :=
  let wide := bv_bit half 13 in
  let w := if wide then W8 else W4 in
  let imm := if wide then bv_zero_extend 12 (rvc_stack_doubleword_memory_offset true half)
    else bv_zero_extend 12 (rvc_stack_word_memory_offset true half) in
  let va := bv_add (read_xreg h rvc_x2) (sext64 imm) in
  let ram := sys_ram sys in
  let cs := hart_csr h in
  let priv := hart_priv h in
  bv_extract 0 2 half = Z_to_bv 2 2 /\
  bv_extract 13 3 half = Z_to_bv 3 (if wide then 7 else 6) /\
  is_aligned va w = true /\
  exists exc walk,
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc) /\
    bus_txns_step bus walk ram ram.

Theorem scalar_exact_board_reachable_observed_compressed_stack_store_translation_traps `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address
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
    scalar_exact_board_aligned_compressed_stack_store_translation_route sys h half tlb) ->
  exists half fetch_txns tlb ic walk exc,
    let wide := bv_bit half 13 in
    let w := if wide then W8 else W4 in
    let imm := if wide then bv_zero_extend 12 (rvc_stack_doubleword_memory_offset true half)
      else bv_zero_extend 12 (rvc_stack_word_memory_offset true half) in
    let va := bv_add (read_xreg h rvc_x2) (sext64 imm) in
    let htrap := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code exc) va in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    let decoded := I_Store w rvc_x2 (bv_extract 2 5 half) (sext64 imm) in
    ST.instr_info_instbits info = bv_zero_extend 32 half /\
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (Some decoded) tlb ic) /\
    HTrap false cause trap_address = HTrap false (exception_code exc) va /\
    translate_addr_direct cfg (hart_csr h) tlb (hart_priv h) AccStore va walk (TransFault exc) /\
    bus_txns_step bus walk ram ram /\
    hart_tlb htrap = tlb /\ hart_icache htrap = ic /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ walk)) htrap ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final htrap final /\
    waiting = false /\ final_mem = mem /\ scalar_board_controls_preserved s final /\
    (scalar_pmm_disabled s PrivM -> scalar_pmm_disabled final PrivM).
Proof.
  intros ram mem initial eff Hinvariant Hpmm Hmacro Hobserve Htyped Hcompressed Hroute.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address execution info
    Hinvariant Hmacro Hobserve Htyped Hcompressed)
    as (_ & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & _).
  pose proof Hmatch as (Hraw_fetch & Hfetch_bus & _).
  destruct (Hroute half fetch_txns tlb ic Hbits Hraw_fetch Hfetch_bus)
    as (Hq & Hf & Haligned & known_exc & known_walk & Hknown & Hknown_bus).
  destruct (scalar_exact_board_aligned_compressed_stack_store_translation_trap_reflects
    initial_ram disk sectors sys h s step_no half tlb ic fetch_txns fetched t_fetch known_walk known_exc
    waiting final final_mem trace cause trap_address (bv_bit half 13) Hinvariant Hq Hf Hmatch Hpmm Haligned Hknown Hknown_bus
    Hmacro Hobserve)
    as (exception & reported & t_translate & t_active & Hlabel & Hfetch &
        _ & _ & _ & Htlb & Hic & Hsource & Hwaiting & Hmemory & Hclocked & Hexact & Hcontrols & Hfinal_pmm).
  exists half, fetch_txns, tlb, ic, known_walk, known_exc.
  refine (conj Hbits (conj Hfetch (conj Hlabel (conj Hknown (conj Hknown_bus (conj Htlb
    (conj Hic (conj _ (conj Hclocked (conj Hexact
      (conj Hwaiting (conj Hmemory (conj Hcontrols Hfinal_pmm))))))))))))).
  rewrite Hlabel. exact Hsource.
Qed.

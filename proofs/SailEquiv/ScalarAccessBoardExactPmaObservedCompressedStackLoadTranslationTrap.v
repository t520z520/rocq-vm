(** * Recover a served aligned stack-relative compressed LOAD translation trap from the typed observation *)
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
  ScalarAccessBoardExactPmaObservedCompressedTrapFetch ScalarAccessRvcStackWordMemoryDecode
  ScalarAccessRvcStackDoublewordMemoryDecode ScalarAccessBoardExactPmaObservedCompressedStackLoad
  ScalarAccessBoardExactPmaCompressedSignedLoadTranslationTrap.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_aligned_compressed_stack_load_translation_route sys h (half : word16) tlb : Prop :=
  let wide := rvc_stack_memory_doubleword half in
  let w := if wide then W8 else W4 in
  let imm := if wide then bv_zero_extend 12 (rvc_stack_doubleword_memory_offset false half)
    else bv_zero_extend 12 (rvc_stack_word_memory_offset false half) in
  let va := bv_add (read_xreg h rvc_x2) (sext64 imm) in
  let ram := sys_ram sys in
  let cs := hart_csr h in
  let priv := hart_priv h in
  bv_extract 0 2 half = Z_to_bv 2 2 /\
  bv_extract 13 3 half = Z_to_bv 3 (if wide then 3 else 2) /\
  bv_unsigned (bv_extract 7 5 half) <> 0 /\
  is_aligned va w = true /\
  exists exc walk,
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransFault exc) /\
    bus_txns_step bus walk ram ram.

Theorem scalar_exact_board_reachable_observed_compressed_stack_load_translation_traps `{FloatOps}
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
    scalar_exact_board_aligned_compressed_stack_load_translation_route sys h half tlb) ->
  exists half fetch_txns tlb ic walk exc,
    let wide := rvc_stack_memory_doubleword half in
    let w := if wide then W8 else W4 in
    let rd := bv_extract 7 5 half in
    let imm := if wide then bv_zero_extend 12 (rvc_stack_doubleword_memory_offset false half)
      else bv_zero_extend 12 (rvc_stack_word_memory_offset false half) in
    let va := bv_add (read_xreg h rvc_x2) (sext64 imm) in
    let htrap := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code exc) va in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    let decoded := I_Load w true rd rvc_x2 (sext64 imm) in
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
    as (Hq & Hf & Hrd & Haligned & exc & walk & Htranslate & Hwalk).
  set (wide := rvc_stack_memory_doubleword half).
  set (w := if wide then W8 else W4).
  set (rd := bv_extract 7 5 half).
  set (imm := if wide then bv_zero_extend 12 (rvc_stack_doubleword_memory_offset false half)
    else bv_zero_extend 12 (rvc_stack_word_memory_offset false half)).
  set (instruction := if wide then sail_rvc_stack_doubleword_memory_instruction false half
    else sail_rvc_stack_word_memory_instruction false half).
  set (redirected := ST.LOAD (imm, ST.Regidx rvc_x2, ST.Regidx rd, false, width_bytes_Z w)).
  assert (Hdecode : sail_misa_c_enabled fetched ->
    decode16 half = Some (I_Load w true rd rvc_x2 (sext64 imm)) /\
    (exists tr, sail_run (with_registers reject_effects) (Sail.ext_decode_compressed half)
      fetched instruction fetched tr) /\
    Sail.execute instruction = ST.returnM (ST.ExecuteAs redirected)).
  { intro Hc. fold wide in Hf. destruct wide.
    - destruct (rvc_stack_doubleword_memory_decode_execute_agrees reject_effects fetched
        half false Hc Hq Hf (fun _ => Hrd)) as (Hsource & tr & Hdecode & Hredirect).
      exact (conj Hsource (conj (ex_intro _ tr Hdecode) Hredirect)).
    - destruct (rvc_stack_word_memory_decode_execute_agrees reject_effects fetched
        half false Hc Hq Hf (fun _ => Hrd)) as (Hsource & tr & Hdecode & Hredirect).
      exact (conj Hsource (conj (ex_intro _ tr Hdecode) Hredirect)). }
  destruct (scalar_exact_board_aligned_compressed_signed_load_translation_trap_reflects
    initial_ram disk sectors sys h s step_no half tlb ic fetch_txns fetched t_fetch
    waiting final final_mem trace cause trap_address instruction w rvc_x2 rd imm walk exc
    Hinvariant Hdecode Hmatch Hpmm Haligned Htranslate Hwalk Hmacro Hobserve)
    as (exception & reported & t_translate & t_active & Hlabel & Hfetch &
      _ & _ & _ & _ & _ & Htlb & Hic & Hsource & Hwaiting & Hmemory &
      Hclocked & Hexact & Hcontrols).
  exists half, fetch_txns, tlb, ic, walk, exc.
  refine (conj Hbits (conj Hfetch (conj Hlabel (conj Htranslate (conj Hwalk (conj Htlb
    (conj Hic (conj _ (conj Hclocked (conj Hexact
      (conj Hwaiting (conj Hmemory Hcontrols)))))))))))).
  rewrite Hlabel. exact Hsource.
Qed.

(** * Recover a served aligned C.LD paged RAM PMP trap from the typed observation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge IrqEquivUpdateFull
  ScalarAccessPointerMask ScalarAccessCounterGates ScalarAccessBoardControls
  ScalarAccessSourceTranslationDeterminism ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaObservedCompressedTrapFetch ScalarAccessRvcMemoryDecode
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaLoadBoardFinishLength
  ScalarAccessBoardExactPmaCompressedLoadReflect ScalarAccessBoardExactPmaLoadTranslationContext
  ScalarAccessBoardExactPmaCompressedLoadPmpTrap.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_aligned_compressed_load_ram_pmp_route sys h (half : word16) tlb : Prop :=
  let imm := sext64 (bv_zero_extend 12 (rvc_doubleword_offset half)) in
  let va := bv_add (read_xreg h (rvc_doubleword_base half)) imm in
  let ram := sys_ram sys in
  let cs := hart_csr h in
  let priv := hart_priv h in
  bv_extract 0 2 half = Z_to_bv 2 0 /\
  bv_extract 13 3 half = Z_to_bv 3 3 /\
  is_aligned va W8 = true /\
  translation_active cs (effective_priv cs priv AccLoad) = true /\
  exists walk pa tlb_data,
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
    bus_txns_step bus walk ram ram /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes W8) = true.

Theorem scalar_exact_board_reachable_observed_compressed_load_ram_pmp_trap `{FloatOps}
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
    scalar_exact_board_aligned_compressed_load_ram_pmp_route sys h half tlb) ->
  exists half fetch_txns tlb ic walk pa tlb_data,
    let va := bv_add (read_xreg h (rvc_doubleword_base half)) (zext64 (rvc_doubleword_offset half)) in
    let h_data := set_tlb (set_icache (set_tlb h tlb) ic) tlb_data in
    let htrap := apply_trap h_data false (exception_code ExcLoadAccessFault) va in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    let decoded := I_Load W8 true (rvc_doubleword_operand half) (rvc_doubleword_base half)
      (zext64 (rvc_doubleword_offset half)) in
    ST.instr_info_instbits info = bv_zero_extend 32 half /\
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (Some decoded) tlb ic) /\
    HTrap false cause trap_address = HTrap false (exception_code ExcLoadAccessFault) va /\
    translate_addr_direct cfg (hart_csr h) tlb (hart_priv h) AccLoad va walk (TransOk pa tlb_data) /\
    bus_txns_step bus walk ram ram /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes W8) = true /\
    pmp_check (csr_pmp (hart_csr h)) (effective_priv (hart_csr h) (hart_priv h) AccLoad)
      pa W8 AccLoad = false /\
    hart_tlb htrap = tlb_data /\ hart_icache htrap = ic /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ walk)) htrap ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final htrap final /\
    waiting = false /\ final_mem = mem /\ scalar_board_controls_preserved s final.
Proof.
  intros ram mem initial Hinvariant Hmacro Hobserve Htyped Hcompressed Hroute.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address execution info
    Hinvariant Hmacro Hobserve Htyped Hcompressed)
    as (_ & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & _).
  pose proof Hmatch as (Hraw_fetch & Hfetch_bus & _ & _ & _).
  destruct (Hroute half fetch_txns tlb ic Hbits Hraw_fetch Hfetch_bus)
    as (Hq & Hf & Haligned & Hpaged & walk & pa & tlb_data & Htranslate & Hwalk & Hrange).
  destruct (scalar_exact_board_aligned_compressed_load_ram_pmp_trap_reflects
    initial_ram disk sectors sys h s step_no half tlb ic fetch_txns fetched t_fetch
    waiting final final_mem trace cause trap_address walk pa tlb_data Hinvariant Hq Hf Hmatch
    Haligned Hpaged Htranslate Hwalk Hrange Hmacro Hobserve)
    as (translated & reported & t_translate & t_active & Hlabel & Hfetch & _ & _ & _ &
      _ & Hdenied & Htlb & Hic & Hsource & Hwaiting & Hmemory & Hclocked & Hexact & Hcontrols).
  exists half, fetch_txns, tlb, ic, walk, pa, tlb_data.
  rewrite <- rvc_doubleword_sign_extended_offset.
  refine (conj Hbits (conj Hfetch (conj Hlabel (conj Htranslate (conj Hwalk (conj Hrange
    (conj Hdenied (conj Htlb (conj Hic (conj _ (conj Hclocked (conj Hexact
      (conj Hwaiting (conj Hmemory Hcontrols)))))))))))))).
  rewrite Hlabel. exact Hsource.
Qed.

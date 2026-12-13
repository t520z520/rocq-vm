(** * Recover a served compressed STORE translation trap over one virtual range *)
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
  ScalarAccessBoardExactPmaObservedCompressedTrapFetch ScalarAccessRvcOrdinaryStoreDecode ScalarAccessRvcOrdinaryStoreDecodeInverse
  ScalarAccessBoardExactPmaCompressedSingletonStoreTranslationTrap.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_compressed_singleton_store_translation_route sys h (half : word16) tlb : Prop :=
  let encoding := rvc_ordinary_store_encoding half in
  let w := rvc_store_width encoding in
  let va := bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding)) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  (exists width rs1 rs2 offset, decode16 half = Some (I_Store width rs1 rs2 offset)) /\
  scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccStore)) va w =
    [(va, width_bytes w)] /\
  exists exc walk,
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc) /\
    bus_txns_step bus walk (sys_ram sys) (sys_ram sys).

Theorem scalar_exact_board_reachable_observed_compressed_singleton_store_translation_trap `{FloatOps}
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
    scalar_exact_board_compressed_singleton_store_translation_route sys h half tlb) ->
  exists half fetch_txns tlb ic exc walk,
    let encoding := rvc_ordinary_store_encoding half in
    let w := rvc_store_width encoding in
    let rs1 := rvc_store_base encoding in
    let rs2 := rvc_store_data_register encoding in
    let imm := sext64 (rvc_store_offset encoding) in
    let va := bv_add (read_xreg h rs1) imm in
    let h_read := set_icache (set_tlb h tlb) ic in
    let htrap := apply_trap h_read false (exception_code exc) va in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    let decoded := I_Store w rs1 rs2 imm in
    ST.instr_info_instbits info = bv_zero_extend 32 half /\
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (Some decoded) tlb ic) /\
    HTrap false cause trap_address = HTrap false (exception_code exc) va /\
    store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) (hart_sbuf h) tlb
      va w (word_to_le_bytes w (read_xreg h rs2)) walk (StoreFault exc va [] tlb) /\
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
  pose proof Hmatch as (Hraw_fetch & Hfetch_bus & _ & _ & _).
  destruct (Hroute half fetch_txns tlb ic Hbits Hraw_fetch Hfetch_bus)
    as ((width & rs1 & rs2 & offset & Hdecode) & Hranges & exc & walk & Htranslation & Hwalk).
  pose proof (rvc_ordinary_store_bits_from_source_decode half width rs1 rs2 offset Hdecode) as Hform.
  destruct (scalar_exact_board_singleton_compressed_store_translation_trap_reflects
    initial_ram disk sectors sys h s step_no half tlb ic fetch_txns fetched t_fetch
    waiting final final_mem trace cause trap_address walk exc Hinvariant Hform Hpmm Hmatch
    Hranges Htranslation Hwalk Hmacro Hobserve)
    as (reported & t_active & Hlabel & Hfetch & _ & Hstore &
      Htlb & Hic & Hsource & Hwaiting & Hmemory & Hclocked & Hexact & Hcontrols).
  exists half, fetch_txns, tlb, ic, exc, walk.
  refine (conj Hbits (conj Hfetch (conj Hlabel (conj Hstore (conj Htlb
    (conj Hic (conj _ (conj Hclocked (conj Hexact
      (conj Hwaiting (conj Hmemory Hcontrols))))))))))).
  rewrite Hlabel. exact Hsource.
Qed.

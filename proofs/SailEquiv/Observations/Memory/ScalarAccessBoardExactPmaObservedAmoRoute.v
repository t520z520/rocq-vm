(** * Recover a served aligned AMO route from actual retirement *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement ClockBridge IrqEquivUpdateFull
  SailPhysicalBus SailScalarPhysicalBus ICacheBoundary MacroSchedule
  ScalarAccessAmoEncoding ScalarAccessPointerMask ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaAtomicSourceCases ScalarAccessBoardExactPmaAmoProtectionTrap
  ScalarAccessBoardExactPmaAmoTranslationFault ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaObservedLrRoute
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_reachable_observed_aligned_amo_route `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace info aw op aq rl rd rs1 rs2 :
  let ram := sys_ram sys in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let raw := scalar_amo_word aw op aq rl rs1 rs2 rd in
  let cs := hart_csr h in
  let w := atomic_width_to_access aw in
  let va := read_xreg h rs1 in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  sail_macro_step handle (input_step_no i) false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle (input_step_no i) false s (board_memory sys)
    waiting trace HRetired ->
  sail_macro_observation handle (input_step_no i) false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  ST.instr_info_instbits info = raw ->
  is_aligned va w = true ->
  hart_wait h = false /\
  exists fetch_txns tlb ic fetched tf walk pa tlb_data,
    scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
      (sys_rom sys) ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic)
      (ST.F_Base raw) tlb fetched tf /\
    Forall scalar_ram_load_store_success fetch_txns /\
    translate_addr_direct cfg cs tlb (hart_priv h) AccAMO va walk (TransOk pa tlb_data) /\
    bus_txns_step bus walk ram ram /\
    pmp_check (csr_pmp cs) (effective_priv cs (hart_priv h) AccAMO) pa w AccAMO = true /\
    range_contains (vb_ram_base board) (vb_ram_size board) pa w = true.
Proof.
  intros ram initial raw cs w va (Hinvariant & Hmachine) Hactual Hretired Htyped
    Hcompressed Hbits Halign.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info raw
    Hinvariant Hactual Hretired Htyped Hcompressed Hbits)
    as (Hwait & txns & tlb & ic & fetched & tf & Hmatch & Hsafe).
  split; [exact Hwait|].
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace Hboundary Hwait Hactual Hretired) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hnonguest & Hvec & Hpmm).
  pose proof Hmatch as (Hsource & Hbus & _).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
    txns 4 raw (decode32 raw) tlb ic ram Hsize Hcoherent Hsource Hbus)) as Hcache.
  destruct (scalar_exact_board_aligned_atomic_source_cases 0x80000000 0 cs tlb
    (hart_priv h) AccAMO false va aw ram Hsize (or_intror (or_intror (conj eq_refl eq_refl))) Halign)
    as (walk & outcome & Htranslate & Hwalk & _ & Hcases).
  destruct outcome as [pa tlb_data|fault].
  - destruct Hcases as (_ & [Hdenied|(Hpmp & Hrange & _)]).
    + set (code := exception_code ExcStoreAccessFault).
      destruct (scalar_exact_board_aligned_amo_protection_trap_from_fetch sys h s (input_step_no i)
        aw op aq rl rs1 rs2 rd tlb ic pa tlb_data txns walk fetched tf
        Hboundary Hwait Hnone Hsafe Hmatch Hpaging Hsatp Hstatus Hlegal
        (Hpmm (effective_priv cs (hart_priv h) AccAMO) (fun _ => Hmachine))
        Halign Htranslate Hwalk Hdenied Hepc Hsd (fun _ => Hnonguest) (Hvec code))
        as (trapped & trap_trace & _ & Hrun & Htrap & _ & _).
      exfalso.
      eapply scalar_exact_board_actual_retirement_excludes_trap;
        [exact Hactual | exact Hretired | exact Hrun | exact Htrap].
    + exists txns, tlb, ic, fetched, tf, walk, pa, tlb_data.
      exact (conj Hmatch (conj Hsafe (conj Htranslate (conj Hwalk (conj Hpmp Hrange))))).
  - destruct (scalar_exact_board_amo_translation_fault_from_matched_policy_with_outcome
      initial_ram disk sectors i sys h s aw op aq rl rd rs1 rs2 txns tlb ic fetched tf walk fault
      Hinvariant Hwait Hnone Hmatch Hsafe Hcache Halign Htranslate Hwalk)
      as (trap_sys & trap_hart & trapped & trap_trace & Hschedule & Hrun & (code & Htrap) & _).
    exfalso.
    eapply scalar_exact_board_actual_retirement_excludes_trap;
      [exact Hactual | exact Hretired | exact Hrun | exact Htrap].
Qed.

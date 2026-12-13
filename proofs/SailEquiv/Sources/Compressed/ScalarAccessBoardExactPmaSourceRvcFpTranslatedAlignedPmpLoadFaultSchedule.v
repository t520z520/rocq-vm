(** Source-only replay for an aligned compressed FP load whose translated
    physical access is denied by PMP. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv FenceEquiv PCBridge ClockBridge
  ScalarAccessDirectTranslationCache ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaBoundary
  ScalarAccessFpLoadExecution BoundaryOutcomeAgreement SeqMacroOutcome
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessOrdinaryTrapHandler
  PmpEquiv Sv39EquivWalkBody ScalarAccessPaging ScalarAccessBoardExactPmaTranslation
  ScalarAccessSourceTranslation ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ICacheBoundary ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaKnownCompressedSourceFetchMatch
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaRvcFpRoutedVirtualFaultSource
  ScalarAccessBoardExactPmaTranslatedAlignedFpLoadPmpFaultBody
  ScalarAccessRvcFpEnabledDecode MacroSchedule.

Open Scope Z_scope.
Import ListNotations.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_rvc_fp_translated_aligned_pmp_load_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs rd (imm : bv 12) walk pa tlb_data,
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    decode16 half = Some (I_FLoad Fp64 rd rs (sext64 imm)) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    let w := scalar_fp_access_width Fp64 in
    is_aligned va w = true /\
    translation_active cs eff = true /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
    exists attrs, pma_check_range cfg pa (width_bytes_Z w) AccLoad false false = Some attrs /\
      pmp_check (csr_pmp cs) eff pa w AccLoad = false.

Definition scalar_exact_board_source_rvc_fp_translated_aligned_pmp_load_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_rvc_fp_translated_aligned_pmp_load_fault_case sys h.

Theorem scalar_exact_board_source_rvc_fp_translated_aligned_pmp_load_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_translated_aligned_pmp_load_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros [(Hreach & Hcoherent & Hboundary) HpmmM] Hexit Htick Hcase Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase as (Hwait & Hnone & Hfp & half & fetch_txns & tlb & ic & rs & rd & imm
    & walk & pa & tlb_data & Hfetch & Hfetch_bus & Hdecode16 & Haligned_va & Hactive
    & Htranslation & Hwalk & attrs & Hpma & Hdeny).
  destruct (scalar_exact_board_sampled_compressed_fetch_match_known_schedule
    sys h s fetch_txns half tlb ic (sys_ram sys) Hboundary Hpaging Hsatp Hpmp Hcoherent
    Haligned Hfetch Hfetch_bus) as (_ & fetched & t_fetch & _ & Hmatch).
  destruct (scalar_exact_board_fetched_rvc_fp_load_decode sys h s _ _ tlb fetched t_fetch
    half rd rs imm Hboundary Hmatch Hfp Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (w := scalar_fp_access_width Fp64).
  set (cs := hart_csr h).
  set (eff := effective_priv cs (hart_priv h) AccLoad).
  set (postfetch := set_icache (set_tlb h tlb) ic).
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  pose proof (scalar_exact_board_translated_aligned_fp_load_pmp_fault_body
    postfetch sys va pa Fp64 walk tlb_data attrs Haligned_va Hactive Htranslation Hwalk
    Hsingle Hpaging Hsatp Hpmp Hdeny Hpma) as Hbody.
  assert (Hshaped : scalar_exact_board_translated_load_access_fault_body
    sys postfetch va va w tlb_data (fun data _ => data = walk)).
  { intros entry Hhart Hcache Hhartid Hclint Hprofile.
    destruct (Hbody entry Hhart Hcache Hprofile Hclint Hhartid)
      as (translated & data & devices & t & Hdata & Hdevices & Hmmio & Hload & Hbus & Hframe & Hcache' & Hregs & Hrunread).
    exists translated, data, devices, t.
    split; [exact Hdata|].
    split; [exact Hrunread|].
    split; [exact Hload|].
    split; [exact Hbus|].
    split; [exact Hmmio|].
    split; [exact Hframe|].
    split; [exact Hcache'|exact Hregs]. }
  destruct (@scalar_exact_board_rvc_fp_load_from_routed_virtual_fault_source
    SailFloatOps sys h s (input_step_no i) half Fp64 rs rd imm compressed va tlb_data
    (fun data => data = walk)
    tlb ic fetch_txns fetched t_fetch waiting final final_mem trace
    Hdecode16 HC Hdecode Hexecute Hfp Hboundary Hwait Hnone Hmatch
    Hpaging Hsatp Hstatus Hpmp (Hpmm eff (fun _ => HpmmM)) Hshaped Hepc Hsd Hgva
    (Hvec (exception_code ExcLoadAccessFault)) Hfixed)
    as (trapped & data_txns & devices & Hshape & Hprojection & Hobserved & Hlabel
      & Hwaiting & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
  set (obs := mkHartMacroObservation
    (HTrap false (exception_code ExcLoadAccessFault) va) (fetch_txns ++ data_txns)).
  exists sys_final, trapped, obs.
  split; [exact Hmem|].
  split.
  - split.
    + split.
      * destruct Hclocked as [[Hpath _ _] _].
        eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * split; [|exact Hexact].
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
        rewrite Hic.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) fetch_txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys)
          ltac:(lia) Hcoherent Hfetch Hfetch_bus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split.
      * right. now exists sys.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_rvc_fp_translated_aligned_pmp_load_fault_matcher
    initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_translated_aligned_pmp_load_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_rvc_fp_translated_aligned_pmp_load_fault_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.

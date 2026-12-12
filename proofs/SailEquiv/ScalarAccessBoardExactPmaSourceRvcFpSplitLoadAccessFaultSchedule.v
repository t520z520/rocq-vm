(** * Source replay for a compressed FP load with a routed access fault *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailRun
  SailMacro
  SailPhysicalBus
  SailScalarPhysicalBus
  ScalarAccessBoardExactPmaBoundary
  BoundaryOutcomeAgreement
  SeqMacroOutcome.

From RocqVM.ISA Require Import Decode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
Open Scope Z_scope.
Import ListNotations.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaTranslatedFirstW8LoadFaultBody
  ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighW8FaultBody
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighAccessFaultRoute
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaTranslatedW8LoadRouteCases
  ScalarAccessBoardExactPmaRvcFpRoutedVirtualFaultSource
  MacroSchedule SailMacroOutcome
  ScalarAccessBoardExactPmaKnownCompressedSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaFetchCoherence
  ICacheBoundary
  ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessRvcFpEnabledDecode.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_rvc_fp_split_load_access_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs rd (imm : bv 12) len second,
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    decode16 half = Some (I_FLoad Fp64 rd rs (sext64 imm)) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    translation_active cs eff = true /\
    scalar_virtual_ranges true va W8 = [(va, len); second] /\
    ((exists pa walk final_tlb,
       translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa final_tlb) /\
       bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
       scalar_exact_board_first_w8_load_access_failure cs eff pa len) \/
     (exists from_rom pa_low pa_high mid_tlb final_tlb walk_low walk_high,
       translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
       scalar_exact_board_memory_read_range from_rom cs eff pa_low len /\
       translate_addr_direct cfg cs mid_tlb priv AccLoad (fst second) walk_high (TransOk pa_high final_tlb) /\
       scalar_exact_board_high_w8_load_access_failure cs eff pa_high (snd second) /\
       bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
       bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys)) \/
     (exists pa_low pa_high mid_tlb final_tlb walk_low walk_high,
       len = 4%nat /\
       translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
       scalar_uniform_width pa_low 4 = W4 /\
       scalar_clint_window pa_low 4 /\
       ~ scalar_clint_native_register_rejected pa_low W4 /\
       pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true /\
       translate_addr_direct cfg cs mid_tlb priv AccLoad (fst second) walk_high (TransOk pa_high final_tlb) /\
       scalar_exact_board_high_w8_load_access_failure cs eff pa_high (snd second) /\
       bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
       bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys))).

Definition scalar_exact_board_source_rvc_fp_split_load_access_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_rvc_fp_split_load_access_fault_case sys h.

Theorem scalar_exact_board_source_rvc_fp_split_load_access_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_split_load_access_fault_case sys h ->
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
  destruct Hcase
    as (Hwait & Hnone & Hfs & half & fetch_txns & tlb & ic & rs & rd & imm
      & len & second & Hfetch & Hbus & Hdecode16 & Hactive & Hplan & Hfailure).
  destruct (scalar_exact_board_sampled_compressed_fetch_match_known_schedule
    sys h s fetch_txns half tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  destruct (scalar_exact_board_fetched_rvc_fp_load_decode sys h s _ _ tlb fetched t_fetch
    half rd rs imm Hboundary Hmatch Hfs Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  change (scalar_virtual_ranges true va W8 = [(va, len); second]) in Hplan.
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  set (postfetch := set_icache (set_tlb h tlb) ic).
  assert (Hmis : is_aligned va W8 = false).
  { destruct (is_aligned va W8) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned _ W8 true Halign) in Hplan. discriminate. }
  assert (Hbody : exists target final_tlb matches,
    scalar_exact_board_translated_load_access_fault_body sys postfetch va target W8 final_tlb matches).
  { destruct Hfailure as
      [(pa & walk & final_tlb & Htranslation & Hwalk & Hdenial) |
       [(from_rom & pa_low & pa_high & mid_tlb & final_tlb & walk_low & walk_high
          & Hlow & Hrange & Hhigh & Hdenial & Hwalk_low & Hwalk_high) |
        (pa_low & pa_high & mid_tlb & final_tlb & walk_low & walk_high & Hlen &
         Hlow & Hwidth & Hwindow & Haccept & Hpmp_low & Hhigh & Hdenial & Hwalk_low & Hwalk_high)]].
    - pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
        Hsingle Htranslation Hwalk) as Hroute.
      destruct (scalar_exact_board_translated_first_w8_load_fault_body
        sys postfetch va len second pa walk final_tlb Hmis Hactive Hplan Htranslation
        Hdenial Hsingle Hwalk Hroute Hpaging Hsatp Hpmp) as (target & matches & Hbody).
      now exists target, final_tlb, matches.
    - destruct (scalar_exact_board_translated_memory_low_high_w8_fault_body
        from_rom postfetch sys va len second pa_low pa_high walk_low walk_high mid_tlb final_tlb
        Hactive Hplan Hlow Hrange Hhigh Hdenial Hsingle Hwalk_low Hwalk_high Hpaging Hsatp Hpmp)
        as (target & matches & Hbody).
      now exists target, final_tlb, matches.
    - subst len.
      pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
        Hsingle Hlow Hwalk_low) as Hroute_low.
      pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
        Hsingle Hhigh Hwalk_high) as Hroute_high.
      pose proof (scalar_exact_board_high_w8_word_access_fault_route
        (hart_csr h) (hart_priv h) mid_tlb va second walk_high pa_high final_tlb
        Hplan Hhigh Hdenial) as Hroute.
      pose proof (scalar_exact_board_clint_translated_first_load_high_access_fault_route_body
        postfetch sys va pa_low pa_high second walk_low walk_high mid_tlb final_tlb
        Hmis Hactive Hplan Hlow Hwidth Hwindow Haccept Hpmp_low Hhigh Hroute
        Hwalk_low Hwalk_high Hroute_low Hroute_high Hpaging Hsatp Hpmp) as Hbody.
      exists (fst second), final_tlb. eexists. exact Hbody. }
  destruct Hbody as (target & final_tlb & matches & Hbody).
  assert (Hshaped : scalar_exact_board_translated_load_access_fault_body sys postfetch va target W8 final_tlb
    (fun data _ => exists devices, matches data devices)).
  { intros entry Hhart Hcache Hhartid Hclint Hprofile.
    destruct (Hbody entry Hhart Hcache Hhartid Hclint Hprofile)
      as (translated & data & devices & t & Hmatches & Hresult).
    exists translated, data, devices, t. split; [now exists devices|exact Hresult]. }
  destruct (@scalar_exact_board_rvc_fp_load_from_routed_virtual_fault_source SailFloatOps
    sys h s (input_step_no i) half Fp64 rs rd imm compressed target final_tlb
    (fun data => exists devices, matches data devices)
    tlb ic fetch_txns fetched t_fetch waiting final final_mem trace
    Hdecode16 HC Hdecode Hexecute Hfs Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp
    (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccLoad) (fun _ => HpmmM))
    Hshaped Hepc Hsd Hgva (Hvec (exception_code ExcLoadAccessFault)) Hfixed)
    as (trapped & data_txns & devices & _ & Hdevices & Hobserved & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
  set (obs := mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) target) (fetch_txns ++ data_txns)).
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
          (sys_ram sys) fetch_txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hfetch Hbus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split.
      * right. now exists sys.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_rvc_fp_split_load_access_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_split_load_access_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_rvc_fp_split_load_access_fault_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.

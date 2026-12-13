(** * Source replay for a compressed FP store with a translation fault on the first fragment *)
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintTranslatedSecondStoreFaultAfterRamFromWalk.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpEnabledDecode
  ScalarAccessBoardExactPmaObservedCompressedTrapFetchFocused.
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv PCBridge
  IrqEquivTimerProfile IrqEquivUpdateFull FenceEquiv MacroSchedule ICacheBoundary SeqMacroOutcome
  BoundaryOutcomeAgreement ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

From Stdlib Require Import Lia.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls SailRunDeterminism
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBaseAluSchedule
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaFetchCoherence SailMacroOutcome.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedFpAlignedLoad
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding ScalarPagingProfilePreservation
  SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetch ICacheBoundary.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveFetchInstructionBits
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardExactPmaObservedRvcFpRoutedWrittenRamFault
  ScalarAccessFpStoreExecution ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaFp64VirtualWriteFaultExecute
  ScalarAccessSetupPmm ScalarAccessVirtualEntry ScalarAccessBoardMisaProfile
  ScalarAccessWriteRangeSource SailEarlyReturn
  ClintEquiv_Profile PmpEquiv
  ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardMachinePmmFramedChain.

Import ListNotations.
From RocqVMProofs.SailEquiv Require Import PmpEquiv ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect ScalarAccessDirectTranslationCache MemComposition.
From RocqVM.ISA Require Import PMP.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaKnownCompressedSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedFpStoreFirstTranslationTrap
  ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual.

Definition scalar_exact_board_source_rvc_fp_first_word_translation_store_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs src (imm : bv 12),
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
        decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
        let va := bv_add (read_xreg h rs) (sext64 imm) in
        let w := scalar_fp_access_width Fp64 in
        let cs := hart_csr h in
        let priv := hart_priv h in
        let eff := effective_priv cs priv AccStore in
        is_aligned va w = false /\
        translation_active cs eff = true /\
        exists len second walk exc,
          scalar_virtual_ranges true va W8 = [(va, len); second] /\
          translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc) /\
          bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys).

Definition scalar_exact_board_source_rvc_fp_first_word_translation_store_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_rvc_fp_first_word_translation_store_fault_case sys h.

Theorem scalar_exact_board_source_rvc_fp_first_word_translation_store_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_first_word_translation_store_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick Hcase Hrun.
  destruct Hmachine as [(Hreach & Hcoherent & Hboundary) HpmmM].
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase
    as (Hwait & Hnone & Hfs & half & txns & tlb & ic & rs & src & imm
      & Hfetch & Hbus & Hdecode16 & Hmisaligned & Hactive & len & second & walk & exc
      & Hplan & Htranslation & Hwalk).
  destruct (scalar_exact_board_sampled_compressed_fetch_match_known_schedule
    sys h s txns half tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  destruct (scalar_exact_board_fetched_rvc_fp_store_decode sys h s _ _ tlb fetched t_fetch
    half rs src imm Hboundary Hmatch Hfs Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (w := scalar_fp_access_width Fp64) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs (hart_priv h) AccStore) in *.
  set (value := read_freg h src).
  set (ram_after := sys_ram sys).
  set (mem_after := board_memory sys).
  pose proof (Hpmm eff (fun _ => HpmmM)) as Heffective_pmm.
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  pose proof (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb priv
    AccStore va walk exc (sys_ram sys) ltac:(change (0 < 0x80000000 <= 0x80000000); clear; lia)
    Htranslation Hwalk) as Hsafe.
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 _ _ _ Hsingle
    (scalar_successful_ram_transactions_routable board _ _ _ Hsafe Hwalk) Hwalk) as Hroute.
  assert (Hcallback : forall entry,
    let postfetch := set_icache (set_tlb h tlb) ic in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    scalar_pmm_disabled entry eff ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry)) (MachineWord.N_to_word 1 1) = true ->
    exists exception tr,
      scalar_address_exception exc exception /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
        (word_to_le_bytes W8 value) walk (StoreFault exc va [] tlb) /\
      sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
        (entry, board_memory sys)
        (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg entry,
          scalar_address_exception_context exception va, sail_pc entry)) (ST.Virtaddr va))
        (entry, mem_after) tr).
  { intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS.
    destruct (scalar_paged_two_range_split va W8 len second Hplan) as (Hlength & Hsplit & _).
    destruct (scalar_exact_board_fp_store_first_translation_fault
      postfetch entry (sys_rom sys) (sys_ram sys) rs src Fp64 imm exc walk
      Hentry Hcache Hpaging Hsatp Hstatus HS Hpmp Hentrycontrols Hpmm' Htranslation Hwalk
      ltac:(right; exists (Z.of_nat len); exact (conj Hlength Hsplit)))
      as (exception & context & t_info & t_addr & t_page & t_write &
          Hinfo & Haddr & Hpage & Hkind & -> & Hstore & Hwrite & Hexplicit).
    set (error := ST.Trap (ST.register_lookup sail_priv_reg entry,
      scalar_address_exception_context exception va, sail_pc entry)).
    assert (Hvirtual : sail_run handle
      (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) 8
        (scalar_store_payload W8 value) (ST.Store ST.Data) false false false)
      (entry, board_memory sys) (Values.Err (Sail.with_excinst_offset error (ST.Virtaddr va)))
      (entry, mem_after) (t_info ++ t_addr ++ t_write)).
    { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|].
      cbn beta. exact Hexplicit. }
    destruct (scalar_exact_board_fp64_execute_from_virtual_write_fault
      postfetch entry entry (board_memory sys) mem_after rs src imm _ _ Hentry Hvirtual)
      as (tr & Hexec).
    exists exception, tr. exact (conj Hkind (conj Hstore Hexec)). }
  destruct (@scalar_exact_board_observed_rvc_fp_store_from_routed_written_ram_fault_classified SailFloatOps
    sys h s (input_step_no i) half Fp64 rs src imm compressed exc va
    ram_after (fun txns => txns = walk)
    tlb ic txns fetched t_fetch waiting final final_mem trace
    Hdecode16 HC Hdecode Hexecute Hfs Hboundary Hwait Hnone Hmatch Heffective_pmm
    ltac:(intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid;
      destruct (Hcallback entry Hentry Hcache Hentrycontrols Hpmm' HS)
        as (exception & tr & Hkind & Hstore & Hexec);
      exists entry, tlb, exception, walk, tr;
      exact (conj eq_refl (conj Hkind (conj Hstore (conj Hroute
        (conj Hentry (conj Hcache (conj (fun _ _ => eq_refl) Hexec))))))))
    Hepc Hsd (fun _ => conj (fun _ => Hgva) (Hvec (exception_code exc))) Hfixed)
    as (trapped & data & Hobserved & Hdata & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram_after)).
  set (obs := mkHartMacroObservation (HTrap false (exception_code exc) va)
    (txns ++ data)).
  exists sys_final, trapped, obs.
  split; [exact Hmem|].
  split.
  - split.
    + split.
      * destruct Hclocked as [[Hpath _ _] _].
        eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * split; [|exact Hexact].
        destruct Hmatch as (Hsource & Hsource_fetch_bus & _).
        change (icache_byte_matches_ram ram_after (hart_icache trapped)).
        rewrite Hic.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hsource Hsource_fetch_bus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split.
      * right. exists (scalar_source_board_ram sys ram_after). exact Hlabel.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_rvc_fp_first_word_translation_store_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_first_word_translation_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_rvc_fp_first_word_translation_store_fault_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.


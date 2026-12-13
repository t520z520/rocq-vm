(** * Match a base FSW whose aligned SIG write is rejected *)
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
  ScalarAccessBoardExactPmaObservedRvcFpRoutedStoreExecutionFault
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessFpStoreExecution ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaFpTranslatedSigVersionStoreWidthFaultBody
  ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessSetupPmm.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaObservedRvcFpBareSigStorePmpFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpBareSigStoreExecuteWrapper
  ScalarAccessBoardExactPmaBareSigFswExecuteWrapper
  ScalarAccessBoardExactPmaFpBareAlignedSigFswFaultBody
  ScalarAccessBoardExactPmaFpBareAlignedSigPlatformStoreFaultBody
  ScalarAccessBoardExactPmaFpTranslatedAlignedSigFswDeviceFaultBody
  ScalarAccessBoardExactPmaFpTranslatedAlignedSigPlatformStoreReservedFaultBody
  ScalarAccessBoardDeviceWordPayload
  ScalarAccessStoreMacro
  ScalarAccessBoardExactPmaBareDeviceStoreWidth
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreSource.

Import ListNotations.
From RocqVMProofs.SailEquiv Require Import PmpEquiv ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect ScalarAccessDirectTranslationCache MemComposition.
From RocqVM.ISA Require Import PMP.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaKnownCompressedSourceFetchMatch
  ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardExactPmaFpBareAlignedStoreProtection
  ScalarAccessBoardExactPmaObservedRvcFpRoutedWrittenRamFault
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRawFpRoutedWrittenRamFault
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessRawFpMemoryEncoding.

Definition scalar_exact_board_source_raw_fp_aligned_sig_fsw_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw fetch_txns tlb ic pa walk final_tlb,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
        bv_extract 0 7 raw = Z_to_bv 7 0x27 /\
        bv_extract 12 3 raw = scalar_fp_mem_funct3 Fp32 /\
        let rs := bv_extract 15 5 raw in
        let src := bv_extract 20 5 raw in
        let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
        let va := bv_add (read_xreg h rs) (sext64 imm) in
        let w := scalar_fp_access_width Fp32 in
        let cs := hart_csr h in
        let priv := hart_priv h in
        let eff := effective_priv cs priv AccStore in
        is_aligned va W4 = true /\
        ((translation_active cs eff = false /\ pa = va /\ walk = [] /\ final_tlb = tlb) \/
         (translation_active cs eff = true /\
          translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) /\
          bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys))) /\
        range_contains sail_sig_base sail_sig_size pa W4 = true /\
        pmp_check (csr_pmp cs) eff pa W4 AccStore = true /\
        (scalar_sig_native_store_target pa W4 = ScalarSigRejected \/
         (pa = scalar_board_sig_platform_write_pa_focused /\
          scalar_sig_native_store_target pa W4 = ScalarSigPlatform /\
          sail_sig_platform_write (sys_sig sys)
            (zext64 (scalar_store_payload W4 (read_freg h src))) = None)).

Definition scalar_exact_board_source_raw_fp_aligned_sig_fsw_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_fp_aligned_sig_fsw_fault_case sys h.

Theorem scalar_exact_board_source_raw_fp_aligned_sig_fsw_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_aligned_sig_fsw_fault_case sys h ->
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
  destruct Hcase as (Hwait & Hnone & Hfs & raw & txns & tlb & ic
    & pa & walk & final_tlb & Hfetch & Hbus & Hopcode & Hwidth & Haligned_store & Hroute
    & Hrange & Hallow & Hreject).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  set (rs := bv_extract 15 5 raw) in *.
  set (src := bv_extract 20 5 raw) in *.
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (w := scalar_fp_access_width Fp32) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs (hart_priv h) AccStore) in *.
  set (value := read_freg h src).
  set (data_trace := walk ++ (if pmp_check (csr_pmp cs) eff pa W4 AccStore then
    [(BusStore pa W4 (le_bytes_to_word64 (word_to_le_bytes W4 value)), BusFault)]
    else [])).
  pose proof (Hpmm eff (fun _ => HpmmM)) as Heffective_pmm.
  assert (Hcanonical : forall entry,
    R_hart (set_icache (set_tlb h tlb) ic) entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    scalar_pmm_disabled entry eff ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry)) (MachineWord.N_to_word 1 1) = true ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body,
      R_hart (set_tlb (set_icache (set_tlb h tlb) ic) final_tlb) body /\
      R_scalar_direct_translation_cache final_tlb body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W4
        (word_to_le_bytes W4 value) data_trace (StoreFault ExcStoreAccessFault va [] final_tlb) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_trace sys sys /\
      exists tr, sail_run handle (Sail.execute (scalar_sail_fp_store Fp32 imm rs src))
        (entry, board_memory sys)
        (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va, sail_pc body)) (ST.Virtaddr va))
        (body, board_memory sys) tr).
  { intros entry Hentry Hcache Hentrycontrols Hpmm' HS Hhartid.
    pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
    set (postfetch := set_icache (set_tlb h tlb) ic).
    pose proof (scalar_paging_registers_from_hart postfetch entry eff Hentry Hpaging Hsatp)
      as Hregisters.
    destruct Hroute as [(Hactive & Hpa & Hwalk & Hfinal) |
      (Hactive & Htranslate & Hwalk)].
    - subst pa walk final_tlb.
      destruct Hreject as [Hnative | (Hplatform & Htarget & Hreserved)].
      * destruct (scalar_exact_board_bare_aligned_sig_fsw_execute_fault
          postfetch sys imm rs src entry va Haligned_store Hrange Hnative Hactive
          Hallow Hpaging Hsatp Hstatus Hpmp Hentry Hcache HS Hpmm' Hhartid Hentrycontrols
          eq_refl) as (tr & Hexec).
        assert (Htranslate : translate_addr_direct cfg cs tlb priv AccStore va []
          (TransOk va tlb)) by (apply TransDirect_Bare; exact Hactive).
        destruct (scalar_exact_board_translated_aligned_sig_store_device_fault_source
          va va W4 value cs priv tlb tlb [] sys Haligned_store Hrange Htranslate
          (ltac:(constructor)) Hsingle Hnative) as (Hstore & Hroutebus & _).
        exists entry. split; [change (R_hart postfetch entry); exact Hentry|].
        split; [exact Hcache|]. split; [intros r Hneq; reflexivity|].
        split; [exact Hstore|]. split; [exact Hroutebus|]. now exists tr.
      * destruct (scalar_exact_board_bare_aligned_sig_platform_fsw_execute_fault
          postfetch sys imm rs src entry va Haligned_store Hrange Hplatform
          Hreserved Hactive Hallow Hpaging Hsatp Hstatus Hpmp Hentry Hcache HS Hpmm'
          Hhartid Hentrycontrols eq_refl) as (tr & Hexec).
        assert (Htranslate : translate_addr_direct
          ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreSource.cfg
          cs tlb priv AccStore va []
          (TransOk ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreSource.pa tlb)).
        { change (translate_addr_direct cfg cs tlb priv AccStore va []
            (TransOk scalar_board_sig_platform_write_pa_focused tlb)).
          rewrite <- Hplatform. apply TransDirect_Bare. exact Hactive. }
        pose proof Hallow as Hallow_va.
        unfold eff in Hallow.
        rewrite Hplatform in Hallow.
        pose proof (@scalar_exact_board_translated_aligned_sig_platform_store_source
          va value cs priv tlb tlb [] sys) as Hsource.
        specialize (Hsource Haligned_store).
        specialize (Hsource Htranslate).
        specialize (Hsource (BusTxns_Nil _ _)).
        specialize (Hsource Hsingle).
        specialize (Hsource Hallow).
        cbv beta iota zeta in Hsource.
        destruct Hsource as (Hstore & Hroutebus & _).
        assert (Hpayload : le_bytes_to_word64 (word_to_le_bytes W4 value) =
            zext64 (scalar_store_payload W4 value)).
        { pose proof (scalar_source_device_w4_store_txn_agrees
            ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreSource.pa value) as Htxn.
          unfold scalar_source_device_store_txn in Htxn.
          pose proof (f_equal (fun t => match fst t with
            | BusStore _ _ data => data | _ => Z_to_bv 64 0 end) Htxn) as Hdata.
          exact Hdata. }
        unfold ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreSource.pa
          in Hstore, Hroutebus.
        rewrite <- Hplatform in Hstore, Hroutebus.
        change (sail_sig_platform_write (sys_sig sys)
          (zext64 (scalar_store_payload W4 value)) = None) in Hreserved.
        rewrite Hreserved in Hstore, Hroutebus.
        rewrite <- Hpayload in Hstore, Hroutebus.
        exists entry. split; [change (R_hart postfetch entry); exact Hentry|].
        split; [exact Hcache|]. split; [intros r Hneq; reflexivity|].
        split.
        { unfold data_trace.
          unfold eff.
          unfold eff, priv in Hallow_va.
          rewrite Hallow_va. cbn. exact Hstore. }
        split.
        { unfold data_trace, eff.
          unfold eff, priv in Hallow_va.
          rewrite Hallow_va. cbn.
          unfold ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreSource.board
            in Hroutebus.
          exact Hroutebus. }
        now exists tr.
    - destruct Hreject as [Hnative | (Hplatform & Htarget & Hreserved)].
      * destruct (scalar_exact_board_translated_aligned_sig_fsw_device_fault_body
          postfetch sys pa imm rs src walk final_tlb Haligned_store Hrange Hactive
          Htranslate Hallow Hnative Hsingle Hwalk Hpaging Hsatp Hstatus Hpmp entry Hentry Hcache
          HS Hpmm' Hhartid Hentrycontrols) as (body & tr & Hexec & Hrelated & Hcache'
            & Hframe & Hstore & Hroutebus & _).
        exists body.
        split; [exact Hrelated|]. split; [exact Hcache'|]. split; [exact Hframe|].
        split; [exact Hstore|]. split; [exact Hroutebus|]. exists tr; exact Hexec.
      * destruct (scalar_exact_board_translated_aligned_sig_fsw_platform_reserved_fault_body
          postfetch sys pa imm rs src walk final_tlb Haligned_store Hrange Hplatform
          Hactive Htranslate Hallow Hreserved Hsingle Hwalk Hpaging Hsatp Hstatus Hpmp
          entry Hentry Hcache HS Hpmm' Hhartid Hentrycontrols)
          as (body & tr & Hexec & Hrelated & Hcache' & Hframe & Hstore & Hroutebus & _).
        exists body.
        split; [exact Hrelated|]. split; [exact Hcache'|]. split; [exact Hframe|].
        split; [exact Hstore|]. split; [exact Hroutebus|]. exists tr; exact Hexec. }
  assert (Hsame : scalar_source_board_ram sys (sys_ram sys) = sys) by (destruct sys; reflexivity).
  destruct (@scalar_exact_board_raw_fp_store_from_routed_written_ram_fault SailFloatOps
    sys h s (input_step_no i) raw Fp32 ExcStoreAccessFault va (sys_ram sys) (fun txns => txns = data_trace)
    tlb ic txns fetched t_fetch waiting final final_mem trace
    Hopcode Hwidth Hfs Hboundary Hwait Hnone Hmatch Heffective_pmm
    ltac:(intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid;
      destruct (Hcanonical entry Hentry Hcache Hentrycontrols Hpmm' HS Hhartid)
        as (body & Hrelated & Hcache' & Hframe & Hstore & Hbusroute & tr & Hexec);
      exists body, final_tlb, (ST.E_SAMO_Access_Fault tt), data_trace, tr;
      split; [reflexivity|]; split; [constructor|];
      rewrite Hsame;
      exact (conj Hstore (conj Hbusroute (conj Hrelated (conj Hcache' (conj Hframe Hexec))))))
    Hepc Hsd (fun _ => conj (fun _ => Hgva) (Hvec (exception_code ExcStoreAccessFault))) Hfixed)
    as (trapped & data & Hobserved & Hdata & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
  set (obs := mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) va)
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
        destruct Hmatch as (Hsource & Hsource_bus & _).
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
        rewrite Hic.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hsource Hsource_bus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split.
      * right. exists sys. now rewrite Hsame in Hlabel.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_fp_aligned_sig_fsw_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_aligned_sig_fsw_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_fp_aligned_sig_fsw_fault_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.


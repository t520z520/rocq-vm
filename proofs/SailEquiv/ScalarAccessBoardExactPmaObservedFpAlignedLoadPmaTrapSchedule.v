(** * Schedule an observed aligned FLW/FLD denied by PMA *)
From Stdlib Require Import List ZArith Relations.Relation_Operators Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge PCBridge PmpEquiv SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv IrqEquivTimerProfile
  IrqEquivUpdateFull FenceEquiv MacroSchedule ICacheBoundary SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule SailPostlude ScalarAccessBoardControls SailRunDeterminism
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBaseAluSchedule
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaFetchCoherence SailMacroOutcome ScalarAccessBoardExactPmaObservedFpAlignedLoad
  ScalarAccessFpLoadExecution ScalarAccessAlignedVirtualLoad ScalarAccessRawFpMemoryEncoding ScalarPagingProfilePreservation
  SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetch ScalarAccessActiveFetchInstructionBits
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardExactPmaObservedFpAlignedLoadTrapClassifier ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaObservedFpAlignedLoadPmaTrap ScalarAccessBoardExactPmaFpAlignedLoadPhysicalFault ScalarAccessOrdinaryTrapHandler ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect ScalarAccessUpdateMip ScalarAccessMacroObservation.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_observed_fp_aligned_load_pma_trap_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc raw fmt cause target,
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause target) /\
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = raw /\
      bv_extract 0 7 raw = Z_to_bv 7 0x07 /\
      bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
      forall sys h tlb ic txns fetched t_fetch,
        R_scalar_exact_board_boundary 0x80000000 sys h s ->
        mem = board_memory sys ->
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) txns (FetchOk 4 raw (decode32 raw) tlb ic)
          (ST.F_Base raw) tlb fetched t_fetch ->
        let va := bv_add (read_xreg h (bv_extract 15 5 raw)) (sext64 (bv_extract 20 12 raw)) in
        is_aligned va (scalar_fp_access_width fmt) = true /\
        exists walk pa tlb',
          translate_addr_direct cfg (hart_csr h) tlb (hart_priv h) AccLoad va walk (TransOk pa tlb') /\
          bus_txns_step bus walk (sys_ram sys) (sys_ram sys) /\
          (forall other_walk exc,
            translate_addr_direct cfg (hart_csr h) tlb (hart_priv h) AccLoad va other_walk (TransFault exc) ->
            bus_txns_step bus other_walk (sys_ram sys) (sys_ram sys)) /\
          (forall sail_pa pbmt translated ttrans,
            sail_run (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
              (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
                (pmp_sail_priv (effective_priv (hart_csr h) (hart_priv h) AccLoad)))
              (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), mem)
              (Values.Ok (sail_pa, pbmt, tt)) translated ttrans ->
            exists data_walk data_pa data_tlb,
              translate_addr_direct cfg (hart_csr h) tlb (hart_priv h) AccLoad va data_walk
                (TransOk data_pa data_tlb) /\
              bus_txns_step bus data_walk (sys_ram sys) (sys_ram sys) /\
              sail_pa = ST.Physaddr data_pa) /\
          (forall other_walk other_pa other_tlb,
            translate_addr_direct cfg (hart_csr h) tlb (hart_priv h) AccLoad va other_walk
              (TransOk other_pa other_tlb) ->
            bus_txns_step bus other_walk (sys_ram sys) (sys_ram sys) ->
            0x80000000 <= bv_unsigned other_pa /\
            Forall scalar_ram_load_store_success other_walk /\
            ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions)
              (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)) =
                scalar_exact_board_pma_regions 0x80000000 /\
            forall translated pbmt ttrans,
              sail_run (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
                (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
                  (pmp_sail_priv (effective_priv (hart_csr h) (hart_priv h) AccLoad)))
                (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), mem)
                (Values.Ok (ST.Physaddr other_pa, pbmt, tt)) translated ttrans ->
              pbmt = ST.PBMT_PMA /\
              ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) (fst translated) =
                scalar_exact_board_pma_regions 0x80000000 /\
              R_pmp (hart_csr h) (fst translated) /\
              pma_check_range cfg other_pa (Z.of_nat (width_bytes (scalar_fp_access_width fmt)))
                AccLoad false false = None /\
              sail_run (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
                (Sail.is_vmem_active
                  (pmp_sail_priv (effective_priv (hart_csr h) (hart_priv h) AccLoad)))
                translated true translated [] /\
              snd translated = mem).

Theorem scalar_exact_board_observed_fp_aligned_load_pma_trap_matcher
    initial_ram disk sectors :
  @scalar_exact_board_ram_outcome_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_fp_aligned_load_pma_trap_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant HpmmM
    (Hexit & Htick & Hfs & Hadmit) Hrun.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  destruct (Hadmit waiting final final_mem trace Hrun)
    as (info & fault_priv & context & fault_pc & raw & fmt & cause & target
      & Hobserved & Htyped & Hcompressed & Hbits & Hopcode & Hwidth & Hroute).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite Hexit in Htyped, Hobserved.
  destruct (scalar_exact_board_reachable_observed_base_trap_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace cause target
    fault_priv context fault_pc info raw Hinvariant Hfixed Hobserved Htyped Hcompressed Hbits)
    as (Hwait & txns & tlb & ic & fetched & t_fetch & Hmatch & Hsafe).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace cause target Hboundary Hwait Hfixed Hobserved) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & _ & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct (Hroute sys h tlb ic txns fetched t_fetch Hboundary eq_refl Hmatch)
    as (Haligned & walk & pa & tlb' & Hserved & Hbus & HfaultRoute & Hsail_route & Hphysical_route).
  set (mem := board_memory sys) in *.
  set (va := bv_add (read_xreg h (bv_extract 15 5 raw)) (sext64 (bv_extract 20 12 raw))) in *.
  assert (Hno_fault : forall other_walk exc,
    translate_addr_direct cfg (hart_csr h) tlb (hart_priv h) AccLoad va other_walk (TransFault exc) ->
    bus_txns_step bus other_walk (sys_ram sys) (sys_ram sys) -> False).
  { intros other_walk exc Hfault Hother_bus.
    destruct (scalar_source_direct_translation_ram_deterministic
      (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg (hart_csr h) tlb (hart_priv h)
      AccLoad va walk (TransOk pa tlb') other_walk (TransFault exc) Hserved Hfault Hbus Hother_bus)
      as (_ & Hwrong). discriminate Hwrong. }
  assert (Hram_base : forall other_walk other_pa other_tlb,
    translate_addr_direct cfg (hart_csr h) tlb (hart_priv h) AccLoad va other_walk
      (TransOk other_pa other_tlb) ->
    bus_txns_step bus other_walk (sys_ram sys) (sys_ram sys) ->
    0x80000000 <= bv_unsigned other_pa).
  { intros. exact (proj1 (Hphysical_route other_walk other_pa other_tlb H H0)). }
  destruct (@scalar_exact_board_observed_fp_aligned_load_trap_classifies SailFloatOps sys h s
    (input_step_no i) raw fmt tlb ic txns fetched t_fetch waiting final final_mem trace cause target
    Hopcode Hwidth Hfs Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp
    (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccLoad) (fun _ => HpmmM)) Haligned Hram_base
    Hepc Hsd (fun exc' _ => conj (fun _ => Hgva) (Hvec (exception_code exc'))) Hfixed Hobserved)
    as [(fault & fault_walk & trapped & Hfault & Hcause & Htarget & Hlabel & Hwaiting & Hmem
          & Hclocked & Hexact & Hcontrols & Hic)
       | (other_walk & other_pa & other_tlb & error & executed & entry & observed & body & t_active
          & Hok & HactiveBus & Hphysical & Hactive & HactiveExit)].
  - exact (False_rect _ (Hno_fault fault_walk fault Hfault (HfaultRoute fault_walk fault Hfault))).
  - destruct HactiveExit as [HactiveExit HentryEq]. subst entry.
    pose proof (Hphysical_route other_walk other_pa other_tlb Hok HactiveBus)
      as (Hlow & Hsafe_walk & Htable_entry & Hroute_data_other).
    pose proof Hphysical as Hphysical_chain.
    destruct Hphysical as
      (fragment_error & translated_pa & pbmt & translated & t_translate & fault_pa & exception
       & read_state & t_read & fault_va & addressed & t_addr & t_trap & Hphysical_error & Hactual
       & Htranslated & _ & _ & _).
    cbn [ST.AccessInfo_eff_privilege] in Htranslated.
    destruct (Hsail_route translated_pa pbmt translated t_translate Htranslated)
      as (source_walk & source_pa & source_tlb & Hsource_route & Hsource_bus & Hsource_pa).
    subst translated_pa.
    pose proof (Hphysical_route source_walk source_pa source_tlb Hsource_route Hsource_bus)
      as (_ & _ & _ & Hroute_data).
    destruct (Hroute_data translated pbmt t_translate Htranslated)
      as (Hpbmt & Htable_translated & Hpmp_translated & Hpma & Hfaultpage & Hmemory_eq).
    destruct translated as [translated_state translated_mem]. simpl in Htable_translated,
      Hpmp_translated, Hfaultpage, Hmemory_eq, Htranslated.
    subst translated_mem.
    assert (Htranslate_exact : sail_run (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
      (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
        (pmp_sail_priv (effective_priv (hart_csr h) (hart_priv h) AccLoad)))
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), mem)
      (Values.Ok (ST.Physaddr source_pa, ST.PBMT_PMA, tt)) (translated_state, mem) t_translate).
    { rewrite <- Hpbmt. exact Htranslated. }
    destruct (scalar_source_direct_translation_ram_deterministic
      (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg (hart_csr h) tlb (hart_priv h)
      AccLoad va source_walk (TransOk source_pa source_tlb) walk (TransOk pa tlb')
      Hsource_route Hserved Hsource_bus Hbus) as (Hwalk_eq & Htranslation_eq).
    injection Htranslation_eq as Hpa_eq Htlb_eq.
    subst source_pa source_tlb.
    destruct (@scalar_exact_board_fp_aligned_load_actual_pma_fault h tlb
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4))
      (sys_rom sys) (sys_ram sys) fmt va pa
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv (effective_priv (hart_csr h) (hart_priv h) AccLoad);
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
      tlb' translated_state source_walk t_translate [] fragment_error executed
      (t_translate ++ t_read ++ t_addr ++ t_trap)
      Haligned
      (scalar_virtual_ranges_aligned va (scalar_fp_access_width fmt)
        (translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccLoad)) Haligned)
      Htable_entry Htable_translated eq_refl
      ltac:(unfold Sail.access_is_gva; destruct (effective_priv (hart_csr h) (hart_priv h) AccLoad); reflexivity)
      Hpmp_translated Hpmp ltac:(exact Hpma)
      Hsource_route Hsource_bus Htranslate_exact Hfaultpage Hactual)
      as (Hsource_load & Hcanonical & Hcanonical_final).
    unfold va in Hsource_load.
    unfold cfg in Hsource_load.
    destruct (scalar_split_load_reported_trap
      (ST.register_lookup sail_priv_reg translated_state)
      (scalar_address_exception_context (ST.E_Load_Access_Fault tt) va)
      (sail_pc translated_state) va) as (reported & Hoff & Hlabel).
    assert (Herror_reported : error = ST.Trap
      (ST.register_lookup sail_priv_reg translated_state, reported, sail_pc translated_state)).
    { rewrite Hphysical_error, Hcanonical. exact Hoff. }
    rewrite Herror_reported in HactiveExit.
    destruct HactiveExit as [Herror_exit Hexec_exit].
    pose proof Herror_exit as Hobserved_step.
    subst error executed.
    pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
    assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
      (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa; reflexivity).
    pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hrel.
    destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys (input_step_no i) false h s
      (board_memory sys) Hrel HS (scalar_exact_boundary_devices _ _ _ _ Hboundary)
      (scalar_exact_boundary_software_mip _ _ _ _ Hboundary))
      as (t_update & Hupdate & Hirq_rel & Hmip & Hmask).
    pose proof (R_hart_active h (sail_mip_before_callback s) Hirq_rel Hwait) as Hirq_active.
    pose proof Hactive as Hactive_exact.
    rewrite Hcanonical_final in Hactive_exact.
    unfold handle, board_memory, board in Hactive_exact.
    cbn [sail_scalar_physical_effects] in Hactive_exact.
    unfold ScalarAccessBoardExactPmaRamOutcomeSchedule.handle,
      ScalarAccessBoardExactPmaRamOutcomeSchedule.board_memory,
      ScalarAccessBoardExactPmaRamOutcomeSchedule.board in Hrun.
    assert (Hfault : sail_macro_observes_hart_outcome handle (input_step_no i) false s
      (board_memory sys) waiting trace (sail_exception_outcome reported)).
    { assert (Houtcome : sail_architectural_outcome
          (ST.register_lookup SailPostlude.sail_hart_state_reg s)
          observed = Some (sail_exception_outcome reported)).
      { rewrite Hobserved_step. cbn [sail_architectural_outcome]. reflexivity. }
      eapply sail_scalar_macro_observes_active;
        [exact Hupdate|exact Hirq_active|exact Hactive_exact|exact Hfixed|exact Houtcome]. }
    rewrite Hlabel in Hfault.
    rewrite (scalar_address_exception_outcome ExcLoadAccessFault (ST.E_Load_Access_Fault tt) va
      ScalarAccessOrdinaryTrapHandler.ScalarAccessLoad) in Hfault.
    pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hobserved Hfault)
      as Hsame.
    injection Hsame as Hcause Htarget.
    subst cause target.
    assert (Hmachine :
      (negb (bool_decide (hart_priv h = PrivM)) &&
        bv_bit (csr_medeleg (hart_csr h)) (Z.to_N (exception_code ExcLoadAccessFault)))%bool = false ->
      bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
      bv_bit (csr_mstatus (hart_csr h)) 38 = false).
    { intros _. exact Hgva. }
    assert (Hvec_fault :
      bv_extract 0 2
        (if (negb (bool_decide (hart_priv h = PrivM)) &&
          bv_bit (csr_medeleg (hart_csr h)) (Z.to_N (exception_code ExcLoadAccessFault)))%bool
         then csr_stvec (hart_csr h) else csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
      bv_extract 0 2
        (if (negb (bool_decide (hart_priv h = PrivM)) &&
          bv_bit (csr_medeleg (hart_csr h)) (Z.to_N (exception_code ExcLoadAccessFault)))%bool
         then csr_stvec (hart_csr h) else csr_mtvec (hart_csr h)) = Z_to_bv 2 1).
    { exact (Hvec (exception_code ExcLoadAccessFault)). }
    set (trapped := apply_trap (set_icache (set_tlb h tlb) ic)
      false (exception_code ExcLoadAccessFault) va).
    destruct (scalar_exact_board_observed_fp_aligned_load_pma_trap_from_active
      sys h s (input_step_no i) raw fmt tlb ic txns fetched t_fetch source_walk
      ExcLoadAccessFault (ST.E_Load_Access_Fault tt) reported info t_active waiting final final_mem trace
      Hopcode Hwidth Hfs Hboundary Hwait Hnone Hmatch Hsource_load Hsource_bus Hsafe_walk
      ScalarAccessOrdinaryTrapHandler ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect ScalarAccessUpdateMip ScalarAccessOrdinaryTrapHandler.ScalarAccessLoad (eq_sym Hoff) Hactive
      Hepc Hsd Hmachine Hvec_fault Hfixed)
      as (Hsource & Hwaiting' & Hmem' & Hobserved' & Hclocked & Hboundary_final & Hcontrols_final).
    exists (scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))), trapped,
      (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) va) (txns ++ source_walk)).
    split; [exact Hmem'|]. constructor.
    + exact Hsource.
    + now rewrite Hexit.
    + exact Hclocked.
    + split.
      * destruct Hclocked as [[Hpath _ _] _].
        eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
      * split; [|exact Hboundary_final].
        destruct Hmatch as (Hfetch_source & Hfetch_bus & _).
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
        unfold trapped. rewrite (scalar_exact_board_successful_fetch_preserves_cache
          0x80000000 h (sys_ram sys) txns 4 raw (decode32 raw) tlb ic (sys_ram sys)
          ltac:(lia) Hcoherent Hfetch_source Hfetch_bus).
        simpl. reflexivity.
Qed.

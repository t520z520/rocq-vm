(** * Replay compressed floating-point stores that commit both fragments to RAM *)
From Stdlib Require Import List ZArith Lia FunctionalExtensionality Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From SailStdpp Require Import MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpEnabledDecode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchTotal.
From RocqVMProofs.SailEquiv Require Import MemComposition SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SailRunDeterminism BoundaryOutcomeAgreement MacroSchedule SeqMacroOutcome
  ScalarAccessLoadRawDecode ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaDataOutcomeSchedule ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardControls ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaClintAlignedLoadRegister
  ScalarAccessPointerMask ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPmaCompressedClintWideLoadData.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace PCBridge ClockBridge IrqEquivUpdateFull ICacheBoundary.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredCompressedFetch JumpAlignment SailRun ScalarAccessFpStoreExecution
  ScalarAccessBoardExactPmaTranslatedRangePairLoadRound
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformLoadBody
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource
  ScalarAccessBoardExactPmaTranslatedMmioProjection.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedRvcFpTranslatedClintStoreFromFetch
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding
  ScalarAccessExecuteStore ScalarAccessBoardExactPmaBareDeviceStoreWidth
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay.
Import ListNotations.
Open Scope Z_scope.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaObservedRvcFpRoutedStoreSuccessWithDrain
  ScalarAccessBoardExactPmaTranslatedHighSigGeometry
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessSetupPmm ScalarAccessVirtualEntry
  ScalarAccessFpStoreExecution ScalarAccessBoardClintMacroSchedule SigEquiv HartStateEquiv
  ScalarAccessDirectTranslationCache ScalarAccessExecuteStore
  ScalarPagingProfilePreservation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessSourceBoardMacro
  ScalarAccessBoardBoundary ScalarAccessPointerMask SailBoardInputs
  SailRun SailEarlyReturn ClockBridge PCBridge ScalarAccessBoardScalarSetup FenceEquiv
  ScalarAccessSourceRamTrace ClintEquiv_Profile PmpEquiv ScalarAccessWriteRangeSource
  ScalarAccessBoardExactPmaFpClintSplitStoreExecuteRoute SailScalarPhysicalBus SailIrqUpdate.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighSigFromWalk
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFpClintSplitStoreCallback.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaKnownCompressedSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledProjection.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighRamFromWalk.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRvcFpRamRamStoreSource
  ScalarAccessBoardExactPmaRvcFpRamRamStoreCallback.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_rvc_fp_ram_ram_store_source_step
    `{FloatOps} initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_rvc_fp_ram_ram_store_source_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    scalar_exact_board_source_labelled_round sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hboundary Hexit Htick Hcase Hrun.
  destruct Hcase as (Hwait & Hnone & Hfp & half & fetch_txns & tlb & ic & rs & src & imm
    & first & pa_low & pa_high & walk_low & walk_high & tlb_mid & tlb_data
    & Hfetch & Hfetch_bus & Hdecode16 & Hmisaligned & Hfirst & Hsplit & Hactive_translation
    & Hlow & Hwalk_low & Hallow_low & Hrange_low & Hhigh & Hwalk_high
    & Hallow_high & Hrange_high & Hram_coherent).
  assert (Htick_eq : input_tick i = (fun _ => true)).
  { apply functional_extensionality. exact Htick. }
  rewrite Hexit, Htick_eq in Hrun.
  destruct Hboundary as ((Hreach & Hcoherent & Hexact) & Hpmm_machine).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & _ & _ & _ & _ & Hpmm).
  destruct (scalar_exact_board_sampled_compressed_fetch_match_known_schedule
    sys h s fetch_txns half tlb ic (sys_ram sys) Hexact Hpaging Hsatp Hlegal
    Hcoherent Haligned
    Hfetch Hfetch_bus) as (_ & fetched & t_fetch & _ & Hmatching).
  destruct (scalar_exact_board_fetched_rvc_fp_store_decode sys h s _ _ tlb fetched t_fetch
    half rs src imm Hexact Hmatching Hfp Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  assert (Heffective_pmm : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccStore)).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hexact) as Hsingle.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (eff := effective_priv cs (hart_priv h) AccStore) in *.
  set (value := read_freg h src).
  set (bytes := word_to_le_bytes W8 value).
  set (low_bytes := firstn (Z.to_nat first) bytes).
  set (high_bytes := skipn (Z.to_nat first) bytes).
  set (mid_ram := mem_write_bytes (sys_ram sys) pa_low low_bytes).
  set (ram_after := mem_write_bytes mid_ram pa_high high_bytes).
  set (post := scalar_source_board_ram sys mid_ram).
  set (buffer := sbuf_enqueue_bytes_aux pa_high high_bytes).
  set (data_txns := walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) ++ walk_high).
  set (postfetch := set_icache (set_tlb h tlb) ic).
  assert (Hdrain : bus_txns_step ram_bus (scalar_drain_txns buffer) (sys_ram post) ram_after).
  { unfold post, buffer, ram_after, ram_bus.
    assert (Hlength : length high_bytes = Z.to_nat (8 - first)).
    { unfold high_bytes, bytes.
      rewrite length_skipn, length_word_to_le_bytes, Z2Nat.inj_sub by lia.
      reflexivity. }
    unfold sail_physical_byte_range in Hrange_high.
    apply bool_decide_eq_true in Hrange_high as [Hlo Hhi].
    assert (Hwrap : bv_unsigned pa_high + Z.of_nat (Z.to_nat (8 - first)) < bv_modulus 64).
    { change (bv_unsigned pa_high + Z.of_nat (Z.to_nat (8 - first)) <= 0x100000000) in Hhi.
      unfold bv_modulus. lia. }
    pose proof (scalar_ram_write_fragment_drains (vb_ram_base board) (vb_ram_size board)
      mid_ram pa_high (Z.to_nat (8 - first)) high_bytes Hlo Hhi Hwrap) as Hdrain.
    rewrite <- Hlength, firstn_all in Hdrain. exact Hdrain. }
  assert (Hcallback : forall entry,
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    R_sail_board_devices sys entry ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry))
      (MachineWord.N_to_word 1 1) = true ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    scalar_pmm_disabled entry eff ->
    exists body tr,
      store_scalar_using translate_addr_direct cfg cs (hart_priv h) [] tlb va W8
        (word_to_le_bytes W8 value) data_txns (StoreOk buffer tlb_data) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_txns sys post /\
      sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
        (entry, board_memory sys) Sail.RETIRE_SUCCESS
        (body, mkSailPhysicalMemory (sys_rom sys) ram_after) tr /\
      R_hart (set_tlb postfetch tlb_data) body /\
      R_scalar_direct_translation_cache tlb_data body /\
      R_sail_board_devices post body /\
      (forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
        ST.register_lookup r body = ST.register_lookup r entry)).
  { intros entry Hentry Hcache Hcontrols Hdevices HS Hhartid Hentry_pmm.
    destruct (scalar_exact_board_rvc_fp_ram_ram_store_callback
      postfetch entry rs src imm va first pa_low pa_high tlb_mid tlb_data
      (sys_rom sys) (sys_ram sys) walk_low walk_high
      Hentry Hcache Hpaging Hsatp Hstatus Hlegal Hcontrols Hentry_pmm HS
      ltac:(reflexivity) Hmisaligned Hfirst Hsplit Hactive_translation
      Hlow Hwalk_low Hallow_low Hrange_low Hhigh Hwalk_high Hallow_high Hrange_high)
      as (body & txns & high_buffer & final_ram & tr & Htxns & Hbuffer & Hstore & _
        & Hbus & Hfinal_ram & _ & Hsafe & Hexec & Hrelated & Hbody_cache & Hframe).
    subst txns high_buffer final_ram.
    assert (Hsafe_data : Forall scalar_ram_load_store_success data_txns).
    { apply Forall_app in Hsafe as [Hsafe_prefix _]. exact Hsafe_prefix. }
    assert (Hroute : bus_txns_step (bus_route_step board (MasterHart 0)) data_txns sys post).
    { apply (scalar_sail_board_ram_trace_routes 0x80000000 _ _ _ Hsingle);
        [eapply scalar_successful_ram_transactions_routable; [exact Hsafe_data|exact Hbus]
        |exact Hbus]. }
    assert (Hbody_clint : R_clint_hart_zero (sys_clint post) body).
    { destruct Hdevices as [[Hmsip Hcmp Htime] _].
      constructor; rewrite Hframe by discriminate; assumption. }
    assert (Hdevices' : R_sail_board_devices post body).
    { eapply (scalar_exact_board_clint_store_devices_frame sys post entry body);
        [reflexivity | exact Hdevices | exact Hbody_clint |].
      intros r Htlb _ _ _. exact (Hframe r Htlb). }
    exists body, tr. split; [exact Hstore|]. split; [exact Hroute|].
    split; [exact Hexec|]. split; [exact Hrelated|].
    split; [exact Hbody_cache|]. split; [exact Hdevices'|].
    intros r Htlb _ _ _. exact (Hframe r Htlb). }
  destruct (scalar_exact_board_observed_rvc_fp_store_from_routed_success_with_drain
    sys h s (input_step_no i) half rs src imm compressed post data_txns
    buffer ram_after tlb ic tlb_data fetch_txns fetched t_fetch waiting final final_mem trace
    Hdecode16 HC Hdecode Hexecute Hfp Hexact Hwait Hnone Hmatching eq_refl eq_refl
    Hdrain
    ltac:(intros entry Hentry Hcache Hcontrols Hdevices HS Hhartid Hlookup;
      assert (Hpmm_entry : scalar_pmm_disabled entry eff);
      [eapply scalar_board_controls_frame_pmm; [|exact Heffective_pmm];
        intros r Hin; unfold scalar_board_control_registers in Hin;
        repeat destruct Hin as [<-|Hin]; try contradiction;
        apply Hlookup; reflexivity || discriminate|];
      destruct (Hcallback entry Hentry Hcache Hcontrols Hdevices HS Hhartid Hpmm_entry)
        as (body & tr & Hstore & Hroute & Hexec & Hrelated & Hbody_cache & Hbody_devices & Hframe);
      exists body, tr;
      exact (conj Hstore (conj Hroute (conj Hexec (conj Hrelated
        (conj Hbody_cache (conj Hbody_devices (fun r Htlb Hmsip Hcmp Htime _ _ _ _ => Hframe r Htlb Hmsip Hcmp Htime))))))))
    Hrun) as (Hsource & Hwaiting & Hmemory & Houtcome & Hclock & Hnext & Hcontrols).
  set (retired := set_sbuf
    (retire_to (set_sbuf (set_icache (set_tlb h tlb_data) ic) buffer)
      (bv_add_Z (hart_pc h) 2)) []) in *.
  set (committed := scalar_source_board_ram post ram_after) in *.
  set (sys_final := scalar_source_board_tick (scalar_source_board retired committed ram_after)) in *.
  exists sys_final, retired,
    (mkHartMacroObservation HRetired (fetch_txns ++ data_txns ++ scalar_drain_txns buffer)).
  split; [exact Hmemory|].
  split.
  - split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm_machine)].
    split.
    + destruct Hclock as [[Hpath _ _] _].
      eapply rt_trans; [exact Hreach|].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hpath).
    + split; [|exact Hnext].
      change (icache_byte_matches_ram ram_after ic).
      apply Hram_coherent.
      exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
        (sys_ram sys) fetch_txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys)
        ltac:(lia) Hcoherent Hfetch Hfetch_bus)).
  - destruct Hclock as [[Hsilent _ _] _].
    split.
    + rewrite <- app_assoc in Hsource.
      split; [right; exists committed; exact Hsource|].
      exact Hsilent.
    + rewrite Hexit. exact Houtcome.
Qed.

Theorem scalar_exact_board_rvc_fp_ram_ram_store_source_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_rvc_fp_ram_ram_store_source_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_rvc_fp_ram_ram_store_source_step;
    [exact Hboundary | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h eq_refl Hboundary).
Qed.

(** * Replay compressed floating-point stores that commit a CLINT word and then RAM bytes *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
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
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_rvc_fp_clint_low_ram_high_store_success_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs src (imm : bv 12)
    second pa_low pa_high walk_low walk_high tlb_mid tlb_data,
    let cs := hart_csr h in
    let eff := effective_priv cs (hart_priv h) AccStore in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
    is_aligned va W8 = false /\
    translation_active cs eff = true /\
    scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
    translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk_low (TransOk pa_low tlb_mid) /\
    scalar_uniform_width pa_low 4%nat = W4 /\
    scalar_clint_window pa_low 4 /\
    ~ scalar_clint_native_register_rejected pa_low W4 /\
    pmp_check (csr_pmp cs) eff pa_low W4 AccStore = true /\
    translate_addr_direct cfg cs tlb_mid (hart_priv h) AccStore (fst second) walk_high
      (TransOk pa_high tlb_data) /\
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high 4 pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high 4 = true /\
    pmp_check (csr_pmp cs) eff pa_high W4 AccStore = true /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys) /\
    icache_byte_matches_ram
      (mem_write_bytes (sys_ram sys) pa_high
        (skipn 4 (word_to_le_bytes W8 (read_freg h src)))) ic.

Definition scalar_exact_board_observed_rvc_fp_clint_low_ram_high_store_success_input
    `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h, mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    scalar_exact_board_observed_rvc_fp_clint_low_ram_high_store_success_case sys h.

Local Lemma scalar_exact_board_clint_store_hart_tlb_irrelevant h tlb s :
  R_hart h s -> R_hart (set_tlb h tlb) s.
Proof.
  intros H.
  destruct h as [priv pc xregs fregs csr reservation waiting sbuf old_tlb icache].
  destruct H as [Hpc Hx Hpriv Hmc Hsc Hextra Hcount Hinh Hf Hfcsr Hpmp Hwait Hboundary].
  destruct Hboundary as [Hsbuf Htrigger Hevent Help].
  constructor; simpl in *; try assumption.
  constructor; simpl; assumption.
Qed.

Theorem scalar_exact_board_observed_rvc_fp_clint_low_ram_high_store_success_step
    `{FloatOps} initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> input_tick i = (fun _ => true) ->
  scalar_exact_board_observed_rvc_fp_clint_low_ram_high_store_success_case sys h ->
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
    & second & pa_low & pa_high & walk_low & walk_high & tlb_mid & tlb_data
    & Hfetch & Hfetch_bus & Hdecode16 & Hmisaligned & Hactive_translation & Hplan
    & Hlow & Hwidth & Hwindow & Hnot_rejected_low & Haccept & Hhigh & Hdeny_high & Hrange_high
    & Hallow_high & Hwalk_low & Hwalk_high & Hram_coherent).
  rewrite Hexit, Htick in Hrun.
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
  set (payload_low := le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes W8 value)))).
  set (high_bytes := skipn 4 (word_to_le_bytes W8 value)).
  set (ram_after := mem_write_bytes (sys_ram sys) pa_high high_bytes).
  set (post := ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_written sys payload_low).
  set (buffer := sbuf_enqueue_bytes_aux pa_high high_bytes).
  set (data_txns := walk_low ++ [(BusStore pa_low W4 payload_low, BusOk (Z_to_bv 64 0))] ++ walk_high).
  set (postfetch := set_icache (set_tlb h tlb) ic).
  destruct (scalar_exact_boundary_devices _ _ _ _ Hexact) as [Hclint_init Hsignals_init].
  unfold scalar_exact_board_fetch_match in Hmatching.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 Hmatching)))) ) as Hfetch_hart.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hmatching)))))) as Hfetch_cache.
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hmatching)))))) as Hfetch_frame.
  assert (Hclint_sample : R_clint_hart_zero (sys_clint sys)
    (sample_retirement_state (sail_mip_before_callback s))).
  { destruct Hclint_init as [Hmsip Hcmp Htime]. constructor.
    - unfold sample_retirement_state, sail_mip_before_callback.
      rewrite (register_lookup_set_other sail_minstret_increment_reg r_msip) by reflexivity.
      rewrite (register_lookup_set_other r_mip r_msip) by reflexivity. exact Hmsip.
    - unfold sample_retirement_state, sail_mip_before_callback.
      rewrite (register_lookup_set_other sail_minstret_increment_reg r_mtimecmp) by reflexivity.
      rewrite (register_lookup_set_other r_mip r_mtimecmp) by reflexivity. exact Hcmp.
    - unfold sample_retirement_state, sail_mip_before_callback.
      rewrite (register_lookup_set_other sail_minstret_increment_reg sail_mtime_reg) by reflexivity.
      rewrite (register_lookup_set_other r_mip sail_mtime_reg) by reflexivity. exact Htime. }
  assert (Hclint_fetch : R_clint_hart_zero (sys_clint sys) fetched).
  { destruct Hclint_sample as [Hmsip Hcmp Htime]. constructor.
    - rewrite Hfetch_frame by discriminate. exact Hmsip.
    - rewrite Hfetch_frame by discriminate. exact Hcmp.
    - rewrite Hfetch_frame by discriminate. exact Htime. }
  assert (Hcontrols_sample : scalar_exact_board_sv39_controls 0x80000000
    (sample_retirement_state (sail_mip_before_callback s))).
  { eapply scalar_exact_board_sv39_controls_frame;
      [|exact (scalar_exact_boundary_controls _ _ _ _ Hexact)].
    intros r Hin. unfold scalar_exact_board_sv39_control_registers in Hin.
    simpl in Hin. destruct Hin as [<-|[<-|[<-|[<-|[]]]]];
      unfold sample_retirement_state, sail_mip_before_callback;
      rewrite register_lookup_set_other by reflexivity;
      rewrite register_lookup_set_other by reflexivity; reflexivity. }
  assert (Hcontrols_fetch : scalar_exact_board_sv39_controls 0x80000000 fetched).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols_sample].
    intros r Hin. apply Hfetch_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin. simpl in Hin.
    intuition subst; discriminate. }
  assert (Hmhartid_fetch : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) fetched = Z_to_bv 64 0).
  { assert (Hmhartid_sample : ST.register_lookup (ST.R_bitvector_64 ST.mhartid)
      (sample_retirement_state (sail_mip_before_callback s)) = Z_to_bv 64 0).
    { unfold sample_retirement_state, sail_mip_before_callback.
      rewrite register_lookup_set_other by reflexivity.
      rewrite register_lookup_set_other by reflexivity.
      exact (scalar_exact_boundary_mhartid _ _ _ _ Hexact). }
    rewrite Hfetch_frame by discriminate. exact Hmhartid_sample. }
  assert (Hdrain : bus_txns_step ram_bus (scalar_drain_txns buffer) (sys_ram post) ram_after).
  { unfold post, buffer, ram_after, ram_bus.
    unfold cfg, board, cs, eff in Hlow, Hhigh, Hactive_translation, Hplan.
    destruct (scalar_exact_board_clint_translated_first_store_ram_high_from_walks
      (set_tlb h tlb) sys fetched va pa_low pa_high second walk_low walk_high tlb_mid tlb_data value
      Hmisaligned Hactive_translation Hplan Hlow Hwidth Hwindow Hnot_rejected_low Haccept
      Hhigh Hdeny_high Hrange_high Hwalk_low Hwalk_high
      (scalar_exact_boundary_single_hart _ _ _ _ Hexact)
      Hfetch_hart Hclint_fetch Hfetch_cache Hpaging Hsatp
      Hcontrols_fetch Hmhartid_fetch Hlegal)
      as (tr & mid & high & tl & th & trace_data & _ & _ & _ & _ & _ & _ & _ & Hdrain0 & _).
    change (bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      (scalar_drain_txns buffer) (sys_ram sys) ram_after).
    exact Hdrain0. }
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
    destruct Hdevices as [Hclint Hsignals].
    destruct (scalar_exact_board_fp64_clint_low_ram_high_execute_callback
      postfetch sys entry rs src imm va pa_low pa_high second walk_low walk_high tlb_mid tlb_data
      ltac:(unfold va, postfetch; simpl; reflexivity)
      Hmisaligned Hactive_translation Hplan Hlow Hwidth Hwindow Hnot_rejected_low Haccept
      Hhigh Hdeny_high Hrange_high Hwalk_low Hwalk_high Hsingle Hentry Hclint Hcache
      Hpaging Hsatp Hstatus Hentry_pmm Hcontrols Hhartid Hlegal HS)
      as (written & body & tr & Hexec & Hstore & Hroute & Hdrain' & Hrelated
        & Hbody_cache & Hbody_clint & Hframe & Hwritten).
    assert (Hwritten' : written = post).
    { unfold post, payload_low, value. exact Hwritten. }
    clear Hwritten. rename Hwritten' into Hwritten.
    subst written.
    assert (Hdevices' : R_sail_board_devices post body).
    { eapply (scalar_exact_board_clint_store_devices_frame sys post entry body);
        [reflexivity| |exact Hbody_clint|exact Hframe].
      split; [exact Hclint|exact Hsignals]. }
    exists body, tr. exact (conj Hstore (conj Hroute
      (conj Hexec (conj Hrelated (conj Hbody_cache (conj Hdevices' Hframe)))))). }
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
      unfold ram_after, high_bytes, value. exact Hram_coherent.
  - destruct Hclock as [[Hsilent _ _] _].
    split.
    + rewrite <- app_assoc in Hsource.
      split; [right; exists committed; exact Hsource|].
      exact Hsilent.
    + rewrite Hexit. exact Houtcome.
Qed.

Theorem scalar_exact_board_observed_rvc_fp_clint_low_ram_high_store_success_source_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_rvc_fp_clint_low_ram_high_store_success_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_observed_rvc_fp_clint_low_ram_high_store_success_step;
    [exact Hboundary|exact Hexit|exact Htick| |exact Hrun].
  exact (Hadmit sys h eq_refl Hboundary).
Qed.

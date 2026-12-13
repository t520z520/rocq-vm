(** * Replay base floating-point stores that commit both fragments to RAM *)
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
#[local] Existing Instance SailFloatOps.
Import ListNotations.
Open Scope Z_scope.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaRawFpRoutedStoreSuccessWithDrain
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
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledProjection.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighRamFromWalk.
From RocqVMProofs.SailEquiv Require Import ScalarAccessGeometry
  ScalarAccessBoardExactPmaFpRamRamStoreCallback.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_source_raw_fp_ram_ram_store_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw fetch_txns tlb ic fmt
    first pa_low pa_high walk_low walk_high tlb_mid tlb_data,
    let rs := bv_extract 15 5 raw in
    let src := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    let w := scalar_fp_access_width fmt in
    let cs := hart_csr h in
    let eff := effective_priv cs (hart_priv h) AccStore in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let bytes := word_to_le_bytes w (read_freg h src) in
    let mid_ram := mem_write_bytes (sys_ram sys) pa_low (firstn (Z.to_nat first) bytes) in
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x27 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
    is_aligned va w = false /\
    0 < first < width_bytes_Z w /\
    first = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w) /\
    translation_active cs eff = true /\
    translate_addr_direct cfg cs tlb (hart_priv h) AccStore va
      walk_low (TransOk pa_low tlb_mid) /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa_low (Z.to_nat first) pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board)
      (vb_ram_size board) pa_low (Z.to_nat first) = true /\
    translate_addr_direct cfg cs tlb_mid (hart_priv h) AccStore
      (@add_vec_int 64 va first) walk_high (TransOk pa_high tlb_data) /\
    bus_txns_step ram_bus walk_high mid_ram mid_ram /\
    scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa_high (Z.to_nat (width_bytes_Z w - first)) pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board)
      (vb_ram_size board) pa_high (Z.to_nat (width_bytes_Z w - first)) = true /\
    (icache_byte_matches_ram (sys_ram sys) ic ->
      icache_byte_matches_ram
        (mem_write_bytes mid_ram pa_high (skipn (Z.to_nat first) bytes)) ic).

Definition scalar_exact_board_source_raw_fp_ram_ram_store_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h, R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_fp_ram_ram_store_case sys h.

Theorem scalar_exact_board_source_raw_fp_ram_ram_store_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_ram_ram_store_case sys h ->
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
  destruct Hcase as (Hwait & Hnone & Hfp & raw & fetch_txns & tlb & ic & fmt
    & first & pa_low & pa_high & walk_low & walk_high & tlb_mid & tlb_data
    & Hfetch & Hfetch_bus & Hopcode & Hwidth & Hmisaligned & Hfirst & Hsplit & Hactive_translation
    & Hlow & Hwalk_low & Hallow_low & Hrange_low & Hhigh & Hwalk_high
    & Hallow_high & Hrange_high & Hram_coherent).
  assert (Htick_eq : input_tick i = (fun _ => true)).
  { apply functional_extensionality. exact Htick. }
  rewrite Hexit, Htick_eq in Hrun.
  destruct Hboundary as ((Hreach & Hcoherent & Hexact) & Hpmm_machine).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & _ & _ & _ & _ & Hpmm).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys) Hexact Hpaging Hsatp Hlegal
    Hcoherent Haligned
    Hfetch Hfetch_bus) as (_ & fetched & t_fetch & _ & Hmatching).
  set (rs := bv_extract 15 5 raw) in *.
  set (src := bv_extract 20 5 raw) in *.
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (w := scalar_fp_access_width fmt) in *.
  assert (Heffective_pmm : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccStore)).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hexact) as Hsingle.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  assert (Hwidth_range : 1 <= width_bytes_Z w <= 8).
  { destruct fmt; cbv [w scalar_fp_access_width width_bytes_Z width_bytes]; lia. }
  pose proof (sail_scalar_page_split va _ Hwidth_range) as Hsail_split.
  rewrite <- Hsplit in Hsail_split.
  set (cs := hart_csr h) in *.
  set (eff := effective_priv cs (hart_priv h) AccStore) in *.
  set (value := read_freg h src).
  set (bytes := word_to_le_bytes w value).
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
    assert (Hlength : length high_bytes = Z.to_nat (width_bytes_Z w - first)).
    { unfold high_bytes, bytes.
      rewrite length_skipn, length_word_to_le_bytes, Z2Nat.inj_sub by lia.
      unfold width_bytes_Z. rewrite Nat2Z.id.
      reflexivity. }
    unfold sail_physical_byte_range in Hrange_high.
    apply bool_decide_eq_true in Hrange_high as [Hlo Hhi].
    assert (Hwrap : bv_unsigned pa_high + Z.of_nat (Z.to_nat (width_bytes_Z w - first)) < bv_modulus 64).
    { change (bv_unsigned pa_high + Z.of_nat (Z.to_nat (width_bytes_Z w - first)) <= 0x100000000) in Hhi.
      unfold bv_modulus. lia. }
    pose proof (scalar_ram_write_fragment_drains (vb_ram_base board) (vb_ram_size board)
      mid_ram pa_high (Z.to_nat (width_bytes_Z w - first)) high_bytes Hlo Hhi Hwrap) as Hdrain.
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
      store_scalar_using translate_addr_direct cfg cs (hart_priv h) [] tlb va w
        (word_to_le_bytes w value) data_txns (StoreOk buffer tlb_data) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_txns sys post /\
      sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
        (entry, board_memory sys) Sail.RETIRE_SUCCESS
        (body, mkSailPhysicalMemory (sys_rom sys) ram_after) tr /\
      R_hart (set_tlb postfetch tlb_data) body /\
      R_scalar_direct_translation_cache tlb_data body /\
      R_sail_board_devices post body /\
      (forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
        ST.register_lookup r body = ST.register_lookup r entry)).
  { intros entry Hentry Hcache Hcontrols Hdevices HS Hhartid Hentry_pmm.
    destruct (scalar_exact_board_fp_ram_ram_store_callback
      postfetch entry fmt rs src imm va first pa_low pa_high tlb_mid tlb_data
      (sys_rom sys) (sys_ram sys) walk_low walk_high
      Hentry Hcache Hpaging Hsatp Hstatus Hlegal Hcontrols Hentry_pmm HS
      ltac:(reflexivity) Hmisaligned Hfirst Hsail_split Hactive_translation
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
  destruct (scalar_exact_board_raw_fp_store_from_routed_success_with_drain
    sys h s (input_step_no i) raw fmt post data_txns
    buffer ram_after tlb ic tlb_data fetch_txns fetched t_fetch waiting final final_mem trace
    Hopcode Hwidth Hfp Hexact Hwait Hnone Hmatching eq_refl eq_refl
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
      (bv_add_Z (hart_pc h) 4)) []) in *.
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
        (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys)
        ltac:(lia) Hcoherent Hfetch Hfetch_bus)).
  - destruct Hclock as [[Hsilent _ _] _].
    split.
    + rewrite <- app_assoc in Hsource.
      split; [right; exists committed; exact Hsource|].
      exact Hsilent.
    + rewrite Hexit. exact Houtcome.
Qed.

Theorem scalar_exact_board_source_raw_fp_ram_ram_store_matcher
    initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_ram_ram_store_input.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_fp_ram_ram_store_step
    initial_ram disk sectors i sys h s waiting final final_mem trace
    Hboundary Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hboundary))) eq_refl) Hrun).
Qed.

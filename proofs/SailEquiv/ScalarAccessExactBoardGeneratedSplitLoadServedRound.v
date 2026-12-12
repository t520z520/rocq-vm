(** Match cross-page LOAD using the actual generated fetch and source event. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart FloatOps Decode Ast.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv RamChunks XRegBridge IrqEquivTimerProfile PmpEquiv Sv39EquivPmpScan
  MemComposition ScalarAccessPointerMask ScalarAccessPaging ScalarMstatusModePreservation
  ScalarAccessBoardScalarSetup ScalarAccessAlignedRange
  ScalarAccessUpdateMip SailBoardInputs IrqEquivUpdateFull
  FenceEquiv ICacheBoundary ScalarAccessTranslatedAlignment ScalarAccessSourceTranslation
  ScalarAccessBoardSourceWalk ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessBoardControls ScalarAccessBoardSoftwareMip ScalarAccessBoardTranslationProfile
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardMisaProfile ScalarAccessBoardClockMisaProfile ScalarAccessBoardReservationProfile
  ScalarAccessBoardPostlude ScalarAccessLoadState TryStepSuccess PrivEquiv_MretSretMacro
  LrScEquiv WfiBoundary ScalarPagingProfilePreservation SatpModePreservation Sv39EquivWalkBody
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaAlignedLoad ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetchCoherence.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTwoFragmentRamLoadReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaActualBaseFetchMatchLean.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaReachableDataProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredNoInterrupt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSourceFetchTotal.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardLoadRoutedApertureClassify.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceServedReadFragmentBytes.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaServedTwoFragmentLoad.
From RocqVMProofs.SailEquiv Require Import ScalarAccessServedTwoReadRanges ScalarAccessMisalignedRam
  ScalarAccessGeometry.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceFetchICacheDeterminism.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceEmptyBufferMacro.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SailMacroOutcome SailRunDeterminism.
From RocqVMProofs.SailEquiv Require Import SailMacroTickResult ScalarAccessBoardExactPmaFetchFaultSchedule.

Import ListNotations.
Open Scope Z_scope.

Section SplitLoadServedRound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_generated_split_load_served_round
    i sys sysbody h s waiting final final_mem trace w (signed : bool)
    (imm : bv 12) rs rd fetched t_fetch event_txns source_boundary :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  (w = W8 -> signed = true) ->
  hart_wait h = false ->
  scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccLoad) ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccLoad) = true ->
  4096 - bv_unsigned (bv_add (read_xreg h rs) (sext64 imm)) mod 4096 < width_bytes_Z w ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  sail_run handle (Sail.fetch tt)
    (sample_retirement_state (sail_mip_before_callback s), memory sys)
    (ST.F_Base (encode_load w signed imm rs rd)) (fetched, memory sys) t_fetch ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (memory sys) waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle (input_step_no i) false s
    (memory sys) waiting trace HRetired ->
  hart_sbuf h = [] ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h (HRetired, HBus event_txns) source_boundary ->
  bus_txns_step route event_txns sys sysbody ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) event_txns ->
  exists sys1,
    waiting = false /\ final_mem = memory sys1 /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s waiting
      sys1 source_boundary final trace (mkHartMacroObservation HRetired event_txns).
Proof.
  intros (Hreach & Hcoherent & Hboundary) Hwidth Hwait Hpmm Hpaged Hcross Hexit Htick
    Hgenerated Hrun Hobserved Hempty Hstep Hroute Haperture.
  pose proof (sail_macro_step_preserves_policy_at_result
    handle (input_step_no i) (input_exit_wait i) (input_tick i) (fun _ => true)
    s (memory sys) waiting final final_mem trace (Htick waiting) Hrun) as Hnormalized.
  rewrite Hexit in Hnormalized.
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace Hboundary Hwait Hnormalized Hobserved) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s
    Hreach Hboundary) as (Hpaging & Hsatp & Hstatus & Hlegal & Hpc & _).
  destruct (scalar_exact_board_actual_base_fetch_match_lean sys h s
    (encode_load w signed imm rs rd) fetched t_fetch
    Hboundary Hpaging Hsatp Hlegal Hcoherent Hpc Hgenerated)
    as (fetch_txns & tlb & ic & Hmatch & Hfetch_ok & Hic).
  pose proof Hmatch as (Hfetch & Hfetch_bus & _).
  assert (Hdecode : decode32 (encode_load w signed imm rs rd) =
      Some (I_Load w signed rd rs (sext64 imm))) by (apply vm_decode_load; exact Hwidth).
  rewrite Hdecode in Hfetch.
  assert (Hrange : forall pa,
    pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 0x80000000 pa W2 = true).
  { intros pa Hallow.
    exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
      0x80000000 0 pa W2 ltac:(lia)) Hallow). }
  destruct (scalar_exact_board_load_routed_aperture_classified cfg
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) h sys sysbody
    fetch_txns event_txns (encode_load w signed imm rs rd)
    w signed rd rs (sext64 imm) tlb ic source_boundary
    Hrange Hcoherent Hfetch Hfetch_bus Hstep Haperture Hroute)
    as (actual_fetch & actual_data & actual_ic & bytes & data_tlb & Hactual_fetch
      & Hload & Hevent & Hactual_fetch_bus & Hdata_bus & Hram & Hsource).
  rewrite Hempty in Hload.
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccLoad).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (width := width_bytes_Z w).
  set (room := 4096 - bv_unsigned va mod 4096).
  set (va_high := @add_vec_int 64 va room).
  set (len_low := Z.to_nat room).
  set (len_high := Z.to_nat (width - room)).
  change (room < width) in Hcross.
  destruct (scalar_paged_cross_page_load_plan (translation_active cs eff) va w Hpaged Hcross)
    as (Hmisaligned & Hranges & Hlen_low & Hlen_high).
  pose proof (proj1 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
    tlb va w actual_data (LoadOk bytes data_tlb) eq_refl Hmisaligned) Hload) as Hranges_load.
  change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w) actual_data
    (LoadOk bytes data_tlb)) in Hranges_load.
  rewrite Hranges in Hranges_load.
  destruct (scalar_served_two_read_ranges 0x80000000 0x80000000 cfg cs priv
    tlb va len_low va_high len_high actual_data bytes data_tlb (sys_ram sys)
    Hranges_load Hdata_bus)
    as (mid_tlb & prefix & suffix & low & high & _ & Hbytes & Hlow & Hhigh & Hprefix & Hsuffix).
  destruct (scalar_source_served_read_fragment_bytes cs priv tlb va len_low prefix low
    mid_tlb (sys_ram sys) Hlen_low Hlow Hprefix)
    as (pa_low & walk_low & Htrans_low & Hwalk_low & Hallow_low & Hrange_low & Hbytes_low).
  destruct (scalar_source_served_read_fragment_bytes cs priv mid_tlb va_high len_high suffix high
    data_tlb (sys_ram sys) Hlen_high Hhigh Hsuffix)
    as (pa_high & walk_high & Htrans_high & Hwalk_high & Hallow_high & Hrange_high & Hbytes_high).
  subst bytes low high.
  assert (Hroom : 0 < room < width).
  { split; [|exact Hcross].
    unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
  assert (Hwidth_range : 1 <= width <= 8).
  { destruct w; cbv [width width_bytes_Z width_bytes]; lia. }
  assert (Hsplit : @Sail.split_on_page_boundary 64 va width = ST.returnM (room, width - room)).
  { pose proof (sail_scalar_page_split va width Hwidth_range) as Hsplit.
    unfold scalar_first_page_bytes in Hsplit. fold room in Hsplit.
    now rewrite Z.min_r in Hsplit by lia. }
  rewrite <- Hdecode in Hfetch, Hactual_fetch.
  pose proof (scalar_source_coherent_base_fetch_icache_deterministic cfg h
    0x80000000 0x80000000 (sys_ram sys)
    actual_fetch (encode_load w signed imm rs rd) tlb actual_ic
    fetch_txns (encode_load w signed imm rs rd) tlb ic (sys_ram sys) (sys_ram sys)
    Hrange Hcoherent Hactual_fetch Hfetch Hactual_fetch_bus Hfetch_bus) as ->.
  destruct (scalar_exact_board_two_fragment_load_from_fetch
    sys h s (input_step_no i) w signed imm rs rd tlb ic pa_low pa_high mid_tlb data_tlb
    room fetch_txns walk_low walk_high fetched t_fetch
    Hwidth Hboundary Hwait Hnone Hfetch_ok Hmatch Hpaging Hsatp Hstatus Hlegal
    Hpmm Hroom Hsplit Hpaged Htrans_low Htrans_high Hwalk_low Hwalk_high
    Hallow_low Hallow_high Hrange_low Hrange_high)
    as (reads_low & reads_high & expected & expected_trace & _ & Hcanonical & Hcandidate & _
      & Hclock & Hnext & Hcontrols & Hcoherence).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hnormalized Hcandidate) as (Hwaiting & Hfinal & Hfinal_mem & Htrace).
  subst waiting final final_mem trace.
  assert (Hfinal_empty : hart_sbuf source_boundary = []).
  { rewrite Hsource. unfold retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hempty. }
  assert (Hsame_buffer : set_sbuf source_boundary [] = source_boundary).
  { destruct source_boundary. cbn in Hfinal_empty. now rewrite Hfinal_empty. }
  cbv zeta in Hclock, Hnext, Hcoherence.
  unfold len_low, len_high, width in Hsource.
  rewrite <- Hsource, Hsame_buffer in Hclock, Hnext, Hcoherence.
  exists (scalar_source_board_tick (scalar_source_board source_boundary sys (sys_ram sys))).
  split; [reflexivity|]. split.
  - reflexivity.
  - constructor.
    + eapply (scalar_source_empty_buffer_bus_macro ram_bus).
      * exact Hempty.
      * exact Hfinal_empty.
      * exact Hstep.
      * rewrite Hevent. eapply bus_txns_step_append; eassumption.
    + now rewrite Hexit.
    + exact Hclock.
    + split.
      * eapply rt_trans; [exact Hreach|].
        destruct Hclock as [[Hschedule _ _] _].
        exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
      * exact (conj (Hcoherence Hcoherent) Hnext).
    + exact Hcontrols.
Qed.

End SplitLoadServedRound.

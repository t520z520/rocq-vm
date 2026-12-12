(** Match an actual generated C.JR/C.JALR retirement and routed source event. *)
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaActualCompressedFetchMatch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaReachableDataProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredNoInterrupt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSourceFetchTotal.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceFetchICacheDeterminism.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceEmptyBufferMacro.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SailMacroOutcome SailRunDeterminism.
From RocqVMProofs.SailEquiv Require Import SailMacroTickResult ScalarAccessBoardExactPmaFetchFaultSchedule.

From RocqVMProofs.SailEquiv Require Import ICacheBoundary
  ScalarAccessBoardExactPmaRvcControl ScalarAccessRvcControlDecode ScalarAccessRvcIndirectJumpDecode
  ScalarAccessSourceRoutedJumpClassifier ScalarAccessBoardRamRouteAccessInversion
  ScalarAccessSourceFetchObservationDeterminism.

From RocqVMProofs.SailEquiv Require Import ExecEquiv_Jump.
Import ListNotations.
Open Scope Z_scope.

Section CIndirectJumpServedRound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_generated_c_indirect_jump_served_round
    i sys sysbody h s waiting final final_mem trace (half : word16) fetched t_fetch event_txns source_boundary (link : bool) :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  bv_extract 12 4 half = Z_to_bv 4 (if link then 9 else 8) ->
  bv_extract 0 7 half = Z_to_bv 7 2 ->
  bv_unsigned (bv_extract 7 5 half) <> 0 ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  sail_run handle (Sail.fetch tt)
    (sample_retirement_state (sail_mip_before_callback s), memory sys)
    (ST.F_RVC half) (fetched, memory sys) t_fetch ->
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
  intros (Hreach & Hcoherent & Hboundary) Hwait Htop Hlow Hrs Hexit Htick
    Hgenerated Hrun Hobserved Hempty Hstep Hroute Haperture.
  pose proof (sail_macro_step_preserves_policy_at_result
    handle (input_step_no i) (input_exit_wait i) (input_tick i) (fun _ => true)
    s (memory sys) waiting final final_mem trace (Htick waiting) Hrun) as Hnormalized.
  rewrite Hexit in Hnormalized.
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace Hboundary Hwait Hnormalized Hobserved) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s
    Hreach Hboundary) as (Hpaging & Hsatp & Hstatus & Hlegal & Hpc & _).
  destruct (scalar_exact_board_actual_compressed_fetch_match sys h s
    half fetched t_fetch
    Hboundary Hpaging Hsatp Hlegal Hcoherent Hpc Hgenerated)
    as (fetch_txns & tlb & ic & Hmatch & Hfetch_ok & Hic).
  pose proof Hmatch as (Hfetch & Hfetch_bus & _).
  pose proof Hfetch as Hsource_fetch.
  set (rs := bv_extract 7 5 half).
  set (rd := rvc_indirect_jump_rd link).
  set (target := sail_jalr_target (read_xreg h rs) (Z_to_bv 12 0)).
  assert (Hkind :
    (exists imm, I_JALR rd rs (Z_to_bv 64 0) = I_JAL rd imm /\ target = bv_add (hart_pc h) imm) \/
    (exists rs' imm, I_JALR rd rs (Z_to_bv 64 0) = I_JALR rd rs' imm /\
      target = bv_and (bv_add (read_xreg h rs') imm) (bv_not (Z_to_bv 64 1)))).
  { right. exists rs, (Z_to_bv 64 0). split; [reflexivity|].
    unfold target. rewrite jalr_target_eq. reflexivity. }
  assert (Hraw : rvc_indirect_jump_encoding link rs = half).
  { unfold rs. apply rvc_indirect_jump_raw_encoding; assumption. }
  assert (Hdecode : decode16 half = Some (I_JALR rd rs (Z_to_bv 64 0))).
  { rewrite <- Hraw at 1. exact (source_rvc_indirect_jump_decode link rs Hrs). }
  rewrite Hdecode in Hsource_fetch.
  assert (Hrange : forall pa,
    pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 0x80000000 pa W2 = true).
  { intros pa Hallow.
    exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
      0x80000000 0 pa W2 ltac:(lia)) Hallow). }
  destruct (scalar_exact_board_ram_routed_access_trace_inverts
    0x80000000 sys sysbody event_txns ltac:(lia) Haperture Hroute)
    as (ram_body & Hram_route & _).
  destruct (scalar_source_jump_routed_bus_step_classified cfg
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
    0x80000000 0x80000000 h (sys_ram sys) ram_bus (sys_ram sys) ram_body
    fetch_txns event_txns 2 (zext32 half) (I_JALR rd rs (Z_to_bv 64 0)) rd target tlb ic source_boundary
    Hkind Hrange ltac:(intros txns result ram1 Hf Hb;
      pose proof (scalar_source_fetch_ram_preserved cfg h
        0x80000000 0x80000000 txns result (sys_ram sys) ram1 Hf Hb) as Hsame;
      rewrite Hsame in Hb; exact (conj Hb Hsame))
    Hcoherent Hsource_fetch Hfetch_bus Hstep Hram_route)
    as (actual_ic & Hactual_fetch & Hactual_bus & _ & Hsource).
  rewrite <- Hdecode in Hactual_fetch.
  pose proof (scalar_source_coherent_compressed_fetch_icache_deterministic cfg h
    0x80000000 0x80000000 (sys_ram sys)
    event_txns (zext32 half) (decode16 half) tlb actual_ic
    fetch_txns (zext32 half) (decode16 half) tlb ic (sys_ram sys) (sys_ram sys)
    Hrange Hcoherent Hactual_fetch Hfetch Hactual_bus Hfetch_bus) as ->.
  destruct (scalar_exact_board_rvc_indirect_jump_from_matched_fetch_with_controls
    sys h s (input_step_no i) fetch_txns half tlb ic fetched t_fetch
    link Hboundary Hwait Hnone Htop Hlow Hrs Hmatch Hfetch_ok)
    as (expected & expected_trace & _ & Hcandidate & _ & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hnormalized Hcandidate) as (Hwaiting & Hfinal & Hfinal_mem & Htraceeq).
  subst waiting final final_mem trace.
  assert (Hfinal_empty : hart_sbuf source_boundary = []).
  { rewrite Hsource. unfold retire_to, write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); exact Hempty. }
  assert (Hsame_buffer : set_sbuf source_boundary [] = source_boundary).
  { destruct source_boundary. cbn in Hfinal_empty. now rewrite Hfinal_empty. }
  assert (Hendpoint :
    set_sbuf (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd
      (bv_add_Z (hart_pc h) 2)) target) [] = source_boundary).
  { rewrite <- Hsource, Hsame_buffer. reflexivity. }
  unfold ScalarAccessBoardExactPmaRvcControl.rvc_control_hart in Hclock, Hnext.
  cbv zeta iota in Hclock, Hnext.
  fold rs rd target in Hclock, Hnext.
  rewrite Hendpoint in Hclock, Hnext.
  exists (scalar_source_board_tick (scalar_source_board source_boundary sys (sys_ram sys))).
  split; [reflexivity|]. split; [reflexivity|].
  constructor.
  - eapply (scalar_source_empty_buffer_bus_macro ram_bus); eassumption.
  - now rewrite Hexit.
  - exact Hclock.
  - split.
    + eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hschedule _ _] _].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
    + split; [|exact Hnext].
      rewrite Hsource.
      unfold retire_to, write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); exact Hic.
  - exact Hcontrols.
Qed.

End CIndirectJumpServedRound.

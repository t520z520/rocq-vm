(** Match an actual generated C.BEQZ or C.BNEZ retirement and its routed source event. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart FloatOps Decode Ast IntArith.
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
  ScalarAccessBoardExactPmaRvcControl ScalarAccessRvcControlDecode
  ScalarAccessSourceRoutedBranchUpperClassifier ExecEquiv_Branch ScalarAccessBoardRamRouteAccessInversion
  ScalarAccessSourceFetchObservationDeterminism.

Import ListNotations.
Open Scope Z_scope.

Section CBranchServedRound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_generated_c_zero_branch_served_round
    i sys sysbody h s waiting final final_mem trace (half : word16) (neq : bool) fetched t_fetch event_txns source_boundary :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  bv_extract 0 2 half = Z_to_bv 2 1 ->
  bv_extract 13 3 half = Z_to_bv 3 (if neq then 7 else 6) ->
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
  intros (Hreach & Hcoherent & Hboundary) Hwait Hquadrant Hfunct Hexit Htick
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
  pose proof (source_rvc_zero_branch_decode half neq Hquadrant Hfunct) as Hdecode.
  set (op := if neq then BrNE else BrEQ).
  set (rs1 := rvc_reg (bv_extract 7 3 half)).
  set (offset := sext64 (rvc_branch_delta half)).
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
  destruct (scalar_source_branch_routed_bus_step_classified cfg
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
    0x80000000 0x80000000 h (sys_ram sys) ram_bus (sys_ram sys) ram_body
    fetch_txns event_txns 2 (zext32 half) op rs1 rvc_x0 offset tlb ic source_boundary
    Hrange ltac:(intros txns result ram1 Hf Hb;
      pose proof (scalar_source_fetch_ram_preserved cfg h
        0x80000000 0x80000000 txns result (sys_ram sys) ram1 Hf Hb) as Hsame;
      rewrite Hsame in Hb; exact (conj Hb Hsame))
    Hcoherent Hsource_fetch Hfetch_bus Hstep Hram_route)
    as (actual_ic & Hactual_fetch & Hactual_bus & _ & Hsource).
  unfold op, rs1, offset in Hactual_fetch.
  rewrite <- Hdecode in Hactual_fetch.
  pose proof (scalar_source_coherent_compressed_fetch_icache_deterministic cfg h
    0x80000000 0x80000000 (sys_ram sys)
    event_txns (zext32 half) (decode16 half) tlb actual_ic
    fetch_txns (zext32 half) (decode16 half) tlb ic (sys_ram sys) (sys_ram sys)
    Hrange Hcoherent Hactual_fetch Hfetch Hactual_bus Hfetch_bus) as ->.
  destruct (scalar_exact_board_c_zero_branch_from_matched_fetch_with_controls
    sys h s (input_step_no i) fetch_txns half tlb ic fetched t_fetch neq
    Hboundary Hwait Hnone Hquadrant Hfunct Hmatch Hfetch_ok)
    as (expected & expected_trace & _ & Hcandidate & _ & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hnormalized Hcandidate) as (Hwaiting & Hfinal & Hfinal_mem & Htraceeq).
  subst waiting final final_mem trace.
  assert (Hfinal_empty : hart_sbuf source_boundary = []).
  { rewrite Hsource. unfold retire_to. exact Hempty. }
  assert (Hsame_buffer : set_sbuf source_boundary [] = source_boundary).
  { destruct source_boundary. cbn in Hfinal_empty. now rewrite Hfinal_empty. }
  unfold ScalarAccessBoardExactPmaRvcControl.rvc_control_hart in Hclock, Hnext.
  cbv zeta iota in Hclock, Hnext.
  rewrite sext64_sign_extend_13 in Hclock, Hnext.
  assert (Hop : vm_bop (if neq then ST.BNE else ST.BEQ) = op).
  { destruct neq; reflexivity. }
  rewrite Hop in Hclock, Hnext.
  fold rs1 offset in Hclock, Hnext.
  assert (Hbranch_pc :
    (match (if eval_branch op (read_xreg h rs1) (read_xreg h rvc_x0)
            then Some (bv_add (hart_pc h) offset) else None) with
     | Some pc => pc
     | None => bv_add_Z (hart_pc h) 2
     end) =
    (if eval_branch op (read_xreg h rs1) (read_xreg h rvc_x0)
     then bv_add (hart_pc h) offset else bv_add_Z (hart_pc h) 2)).
  { now destruct (eval_branch op (read_xreg h rs1) (read_xreg h rvc_x0)). }
  rewrite Hbranch_pc in Hclock, Hnext.
  assert (Hzero : write_xreg (set_icache (set_tlb h tlb) ic) rvc_x0
    (bv_add_Z (hart_pc h) 2) = set_icache (set_tlb h tlb) ic) by reflexivity.
  rewrite Hzero in Hclock, Hnext.
  let clock_type := type of Hclock in
  lazymatch clock_type with
  | scalar_board_clocked_macro_execution _ _ _ _ _ _ (set_sbuf ?retired []) _ =>
      assert (Hretired : source_boundary = retired) by
        (rewrite Hsource; reflexivity);
      rewrite <- Hretired, Hsame_buffer in Hclock, Hnext
  end.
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
      unfold retire_to. exact Hic.
  - exact Hcontrols.
Qed.

End CBranchServedRound.

(** Match an actual generated RV64M retirement and its routed source event. *)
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaActualBaseFetchMatchLean.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaReachableDataProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredNoInterrupt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSourceFetchTotal.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceFetchICacheDeterminism.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceEmptyBufferMacro.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SailMacroOutcome SailRunDeterminism.
From RocqVMProofs.SailEquiv Require Import SailMacroTickResult ScalarAccessBoardExactPmaFetchFaultSchedule.

From RocqVMProofs.SailEquiv Require Import ICacheBoundary
  ScalarAccessBoardExactPmaMul ScalarAccessBoardDispatchMulDiv
  ScalarAccessBoardPagedMul ScalarAccessBoardPagedDiv MulEquiv_Macro MulEquiv_DivMacro
  ScalarAccessSourceRoutedMulDivClassifier ScalarAccessBoardRamRouteAccessInversion
  ScalarAccessSourceFetchObservationDeterminism.

Import ListNotations.
Open Scope Z_scope.

Section MulDivServedRound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_generated_mul_div_served_round
    i sys sysbody h s waiting final final_mem trace (instruction : DecodedMulDiv) (rd : reg_id) fetched t_fetch event_txns source_boundary :
  let raw := encode_board_mul_div instruction rd in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  mul_div_decoded_ok instruction ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  sail_run handle (Sail.fetch tt)
    (sample_retirement_state (sail_mip_before_callback s), memory sys)
    (ST.F_Base raw) (fetched, memory sys) t_fetch ->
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
  intros raw (Hreach & Hcoherent & Hboundary) Hwait Hvalid Hexit Htick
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
    raw fetched t_fetch
    Hboundary Hpaging Hsatp Hlegal Hcoherent Hpc Hgenerated)
    as (fetch_txns & tlb & ic & Hmatch & Hfetch_ok & Hic).
  pose proof Hmatch as (Hfetch & Hfetch_bus & _).
  set (ins := vm_mul_div_instr instruction rd).
  set (value := mul_div_value instruction h).
  assert (Hdecode : decode32 raw = Some ins).
  { unfold raw, ins. destruct instruction as [c|c]; cbn [mul_div_decoded_ok
      encode_board_mul_div vm_mul_div_instr] in Hvalid |- *.
    - exact (ScalarAccessBoardPagedMul.board_mul_decode_source c rd Hvalid).
    - exact (ScalarAccessBoardPagedDiv.board_div_decode_source c rd). }
  assert (Hkind :
    (exists op rs1 rs2, ins = I_MulDiv op rd rs1 rs2 /\
      value = eval_muldiv64 op (read_xreg h rs1) (read_xreg h rs2)) \/
    (exists op rs1 rs2, ins = I_MulDiv32 op rd rs1 rs2 /\
      value = eval_muldiv32 op (read_xreg h rs1) (read_xreg h rs2))).
  { unfold ins, value. destruct instruction as [c|c]; destruct c;
      cbn [vm_mul_div_instr vm_mul_instr vm_div_instr mul_div_value mul_value div_value];
      first [left; do 3 eexists; split; reflexivity
            |right; do 3 eexists; split; reflexivity]. }
  pose proof Hfetch as Hsource_fetch.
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
  destruct (scalar_source_mul_div_routed_bus_step_classified cfg
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
    0x80000000 0x80000000 h (sys_ram sys) ram_bus (sys_ram sys) ram_body
    fetch_txns event_txns 4 raw ins rd value tlb ic source_boundary
    Hkind Hrange ltac:(intros txns result ram1 Hf Hb;
      pose proof (scalar_source_fetch_ram_preserved cfg h
        0x80000000 0x80000000 txns result (sys_ram sys) ram1 Hf Hb) as Hsame;
      rewrite Hsame in Hb; exact (conj Hb Hsame))
    Hcoherent Hsource_fetch Hfetch_bus Hstep Hram_route)
    as (actual_ic & Hactual_fetch & Hactual_bus & _ & Hsource).
  rewrite <- Hdecode in Hactual_fetch.
  pose proof (scalar_source_coherent_base_fetch_icache_deterministic cfg h
    0x80000000 0x80000000 (sys_ram sys)
    event_txns raw tlb actual_ic
    fetch_txns raw tlb ic (sys_ram sys) (sys_ram sys)
    Hrange Hcoherent Hactual_fetch Hfetch Hactual_bus Hfetch_bus) as ->.
  destruct (scalar_exact_board_mul_div_from_matched_fetch_with_controls sys h s (input_step_no i)
    instruction rd tlb ic fetch_txns fetched t_fetch Hboundary Hwait Hnone Hvalid
    Hmatch Hfetch_ok)
    as (expected & expected_trace & _ & Hcandidate & _ & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hnormalized Hcandidate) as (Hwaiting & Hfinal & Hfinal_mem & Htraceeq).
  subst waiting final final_mem trace.
  assert (Hfinal_empty : hart_sbuf source_boundary = []).
  { rewrite Hsource. unfold retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hempty. }
  assert (Hsame_buffer : set_sbuf source_boundary [] = source_boundary).
  { destruct source_boundary. cbn in Hfinal_empty. now rewrite Hfinal_empty. }
  cbv zeta in Hclock, Hnext.
  fold value in Hclock, Hnext.
  rewrite <- Hsource, Hsame_buffer in Hclock, Hnext.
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
      rewrite Hsource. unfold retire_to, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); exact Hic.
  - exact Hcontrols.
Qed.

End MulDivServedRound.

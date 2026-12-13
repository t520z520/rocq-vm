(** Match an actual generated compressed EBREAK trap and its routed source event. *)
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaSoftwareTrap.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardSoftwareTrapApertureClassify.
From RocqVMProofs.SailEquiv Require Import EcallEbreakEquiv_RvcActiveMacro.

From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardGeneratedCompressedEbreakServedRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedCompressedTrapFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchReplay.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Section ObservedCompressedEbreakServedRound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_observed_compressed_ebreak_served_round
    i sys sysbody h s waiting final final_mem trace fault_priv context fault_pc info event_txns source_boundary :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  sail_macro_observation handle (input_step_no i) false initial
    s (memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting
      (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) ->
  ST.instr_info_compressed info = true ->
  ST.instr_info_instbits info = zext32 c_ebreak_half ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (memory sys) waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle (input_step_no i) false s
    (memory sys) waiting trace (HTrap false 3 (hart_pc h)) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h (HTrap false 3 (hart_pc h), HBus event_txns) source_boundary ->
  bus_txns_step route event_txns sys sysbody ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) event_txns ->
  exists sys1,
    waiting = false /\ final_mem = memory sys1 /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s waiting
      sys1 source_boundary final trace (mkHartMacroObservation (HTrap false 3 (hart_pc h)) event_txns).
Proof.
  intros initial Hinv Hexit Htick Htyped Hcompressed Hbits Hrun Hobserved
    Hstep Hroute Haperture.
  pose proof (sail_macro_step_preserves_policy_at_result
    handle (input_step_no i) (input_exit_wait i) (input_tick i) (fun _ => true)
    s (memory sys) waiting final final_mem trace (Htick waiting) Hrun) as Hnormalized.
  rewrite Hexit in Hnormalized.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    3 (hart_pc h) (ST.Trap (fault_priv, context, fault_pc)) info
    Hinv Hnormalized Hobserved Htyped Hcompressed)
    as (Hwait & half & txns & tlb & ic & fetched & tf & Hhalf & Hmatching & _).
  assert (Hword : half = c_ebreak_half).
  { apply bv_eq.
    pose proof (f_equal (fun w : word32 => bv_unsigned w)
      (eq_trans (eq_sym Hhalf) Hbits)) as Hvalue.
    unfold zext32 in Hvalue.
    now rewrite !bv_zero_extend_unsigned in Hvalue by (change (16 <= 32)%N; lia). }
  subst half.
  destruct Hmatching as (_ & _ & _ & Hfetch & _).
  pose proof Hinv as (_ & _ & Hboundary).
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  eapply scalar_exact_board_generated_compressed_ebreak_served_round; eassumption.
Qed.

End ObservedCompressedEbreakServedRound.

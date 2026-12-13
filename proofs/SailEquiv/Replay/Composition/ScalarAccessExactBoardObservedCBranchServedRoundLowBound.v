(** Derive the compressed branch RAM aperture from lower bounds on actual request addresses. *)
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredFetchWitness
  ScalarAccessExactBoardGeneratedCBranchServedRound
  ScalarAccessExactBoardRetiredBusLowBound.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredBaseFetchFocused.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRvcControl.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchCoherence.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Section ObservedCBranchServedLowBound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Definition req_addr := ScalarAccessExactBoardRetiredBusLowBound.req_addr.

Theorem scalar_exact_board_observed_c_zero_branch_served_round_low_bound
    i sys sysbody h s waiting final final_mem trace (half : word16) (neq : bool) info event_txns source_boundary :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  input_exit_wait i = false /\ macro_ticks_once i /\
    sail_macro_observes_hart_outcome handle (input_step_no i) false s
      (memory sys) waiting trace HRetired ->
  sail_macro_observation handle (input_step_no i) false initial
    s (memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = true ->
  ST.instr_info_instbits info = zext32 half ->
  bv_extract 0 2 half = Z_to_bv 2 1 ->
  bv_extract 13 3 half = Z_to_bv 3 (if neq then 7 else 6) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i)
    (input_tick i) s (memory sys) waiting final final_mem trace ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h (HRetired, HBus event_txns) source_boundary ->
  bus_txns_step route event_txns sys sysbody ->
  Forall (fun txn => 0x80000000 <= bv_unsigned (req_addr (fst txn))) event_txns ->
  exists sys1,
    waiting = false /\ final_mem = memory sys1 /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s waiting
      sys1 source_boundary final trace (mkHartMacroObservation HRetired event_txns).
Proof.
  intros initial Hinv (Hexit & Htick & Hretired) Hobservation Hcompressed Hbits Hquadrant Hfunct
    Hrun Hstep Hroute Hlow.
  pose proof (sail_macro_step_preserves_policy_at_result
    handle (input_step_no i) (input_exit_wait i) (input_tick i) (fun _ => true)
    s (memory sys) waiting final final_mem trace (Htick waiting) Hrun) as Hnormalized.
  rewrite Hexit in Hnormalized.
  destruct (scalar_exact_board_reachable_observed_retirement_fetch_bits
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    Hinv Hnormalized Hretired)
    as (Hwait & observed_info & fetch_txns & tlb & ic & fetched & t_fetch & Hobserved & _ & Hform).
  pose proof (sail_macro_observation_unique handle (input_step_no i) false (fun _ => true)
    initial s (memory sys) waiting final final_mem trace waiting final final_mem trace
    Hnormalized Hnormalized _ _ Hobserved Hobservation) as Hselected.
  pose proof (f_equal smo_raw_step Hselected) as Hstep_eq.
  assert (Hinfo : observed_info = info).
  { change (ST.Step_Execute (ST.Retire_Success tt, observed_info) =
      ST.Step_Execute (ST.Retire_Success tt, info)) in Hstep_eq.
    now inversion Hstep_eq. }
  subst observed_info.
  destruct Hform as [(raw & Hbase & _) | (actual_half & _ & Hactual_bits & Hmatching)];
    [congruence|].
  assert (Hhalf : actual_half = half).
  { apply bv_eq.
    pose proof (f_equal (fun w : word32 => bv_unsigned w)
      (eq_trans (eq_sym Hactual_bits) Hbits)) as Hvalue.
    unfold zext32 in Hvalue.
    now rewrite !bv_zero_extend_unsigned in Hvalue by (change (16 <= 32)%N; lia). }
  subst actual_half.
  destruct Hmatching as (_ & _ & _ & Hfetch & _).
  pose proof Hinv as (_ & Hcoherent & Hboundary).
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  assert (Haperture : Forall (fun txn =>
    req_in_range 0x80000000 0x80000000 (fst txn) = true) event_txns).
  { eapply scalar_exact_board_retired_bus_low_bound_is_ram; eassumption. }
  eapply scalar_exact_board_generated_c_zero_branch_served_round; eassumption.
Qed.

End ObservedCBranchServedLowBound.

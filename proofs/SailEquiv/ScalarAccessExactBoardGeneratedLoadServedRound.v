(** Match successful RAM LOAD using the actual generated fetch and source event. *)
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessDecodedDataOpcode ScalarAccessLoadRawDecode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardGeneratedAlignedLoadServedRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardGeneratedMisalignedSingleLoadServedRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardGeneratedSplitLoadServedRound.

Import ListNotations.
Open Scope Z_scope.

Section LoadServedRound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_generated_load_served_round_from_raw
    i sys sysbody h s waiting final final_mem trace w (signed : bool)
    (raw : bv 32) (delta : bv 64) rs rd fetched t_fetch event_txns source_boundary :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  decode32 raw = Some (I_Load w signed rd rs delta) ->
  hart_wait h = false ->
  scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccLoad) ->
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
  intros Hinv Hdecode Hwait Hpmm Hexit Htick Hfetch Hrun Hobserved
    Hempty Hstep Hroute Haperture.
  pose proof (scalar_decoded_load_opcode raw w signed rd rs delta Hdecode) as Hopcode.
  destruct (scalar_load_raw_decode raw w signed rd rs delta Hopcode Hdecode)
    as (imm & Hraw & Hdelta & Hwidth).
  subst raw delta.
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  destruct (is_aligned va w) eqn:Halign.
  - eapply scalar_exact_board_generated_aligned_load_served_round; eassumption.
  - destruct (translation_active (hart_csr h)
      (effective_priv (hart_csr h) (hart_priv h) AccLoad)) eqn:Hpaged.
    + destruct (4096 - bv_unsigned va mod 4096 <? width_bytes_Z w) eqn:Hcross.
      * apply Z.ltb_lt in Hcross.
        eapply scalar_exact_board_generated_split_load_served_round; eassumption.
      * assert (Hsingle : scalar_virtual_ranges
            (translation_active (hart_csr h)
              (effective_priv (hart_csr h) (hart_priv h) AccLoad)) va w =
            [(va, width_bytes w)]).
        { unfold scalar_virtual_ranges, width_bytes_Z in *.
          now rewrite Hpaged, Hcross. }
        eapply scalar_exact_board_generated_misaligned_single_load_served_round; eassumption.
    + assert (Hsingle : scalar_virtual_ranges
          (translation_active (hart_csr h)
            (effective_priv (hart_csr h) (hart_priv h) AccLoad)) va w =
          [(va, width_bytes w)]) by (unfold scalar_virtual_ranges; now rewrite Hpaged).
      eapply scalar_exact_board_generated_misaligned_single_load_served_round; eassumption.
Qed.

End LoadServedRound.

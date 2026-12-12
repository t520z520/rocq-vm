(** * Replay observed single-fragment misaligned floating-point RAM reads *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull FenceEquiv MacroSchedule ICacheBoundary SeqMacroOutcome
  BoundaryOutcomeAgreement ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

From Stdlib Require Import Lia.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls SailRunDeterminism
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBaseAluSchedule
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaFetchCoherence SailMacroOutcome.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedFpMisalignedLoad
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding ScalarPagingProfilePreservation
  SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetch ICacheBoundary.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_observed_fp_misaligned_load_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info raw fmt,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = raw /\
      bv_extract 0 7 raw = Z_to_bv 7 0x07 /\
      bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
      forall sys h tlb ic txns fetched t_fetch,
        R_scalar_exact_board_boundary 0x80000000 sys h s ->
        mem = board_memory sys ->
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) txns (FetchOk 4 raw (decode32 raw) tlb ic)
          (ST.F_Base raw) tlb fetched t_fetch ->
        let cs := hart_csr h in
        let priv := hart_priv h in
        let va := bv_add (read_xreg h (bv_extract 15 5 raw)) (sext64 (bv_extract 20 12 raw)) in
        hart_scalar_paging_profile h /\
        hart_satp_mode_legal h /\
        scalar_mstatus_mode_legal (csr_mstatus cs) /\
        sv39_pmp_addresses_legal (csr_pmp cs) /\
        scalar_pmm_disabled s (effective_priv cs priv AccLoad) /\
        let w := scalar_fp_access_width fmt in
        is_aligned va w = false /\
        scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccLoad)) va w =
          [(va, width_bytes w)] /\
        (forall walk pa tlb',
          translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
          bus_txns_step bus walk (sys_ram sys) (sys_ram sys) ->
          0x80000000 <= bv_unsigned pa).

Theorem scalar_exact_board_observed_fp_misaligned_load_outcome_matcher
    initial_ram disk sectors :
  @scalar_exact_board_ram_outcome_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_fp_misaligned_load_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ (Hexit & Htick & Hfs & Hadmit) Hrun.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  destruct (Hadmit waiting final final_mem trace Hrun)
    as (info & raw & fmt & Htyped & Hcompressed & Hbits & Hopcode & Hwidth & Hprofile).
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite <- Hactive in Htyped.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info
    raw Hinvariant Hfixed Hretired Htyped Hcompressed Hbits)
    as (Hwait & txns & tlb & ic & fetched & t_fetch & Hmatch & Hsafe).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace Hboundary Hwait Hfixed Hretired) as Hnone.
  destruct (Hprofile sys h tlb ic txns fetched t_fetch Hboundary eq_refl Hmatch)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Hpmm & Hmisaligned & Hranges & Hroute).
  destruct (@scalar_exact_board_observed_fp_misaligned_load_reflects SailFloatOps sys h s (input_step_no i)
    raw fmt tlb ic txns fetched t_fetch waiting final final_mem trace Hopcode Hwidth Hfs
    Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp Hpmm Hmisaligned Hranges Hroute Hfixed Hretired)
    as (data_txns & retired & Hlabel & _ & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  exists (scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys))), retired,
    (mkHartMacroObservation HRetired (txns ++ data_txns)).
  split; [exact Hmem|]. constructor.
  - cbn [scalar_source_board_tick scalar_source_board sys_ram].
    exact Hlabel.
  - now rewrite Hexit.
  - exact Hclocked.
  - split.
    + destruct Hclocked as [[Hpath _ _] _].
      eapply rt_trans; [exact Hreach|].
      now apply scalar_exact_board_silent_steps_reachable.
    + split; [|exact Hexact].
      destruct Hmatch as (Hsource & Hbus & _).
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache retired)).
      rewrite Hic.
      exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
        (sys_ram sys) txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
        Hcoherent Hsource Hbus)).
  - exact Hcontrols.
Qed.

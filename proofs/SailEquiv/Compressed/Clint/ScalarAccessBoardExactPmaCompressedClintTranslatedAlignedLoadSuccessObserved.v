(** * Observed retirement of aligned translated compressed CLINT loads *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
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
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPmaCompressedClintWideLoadData.
From RocqVMProofs.SailEquiv Require Import PCBridge ClockBridge IrqEquivUpdateFull ICacheBoundary.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredFetchWitness
  ScalarAccessRvcOrdinaryLoadDecode ScalarAccessBoardExactPmaClintTranslatedAlignedLoadSuccessObserved
  ScalarAccessBoardExactPmaCompressedClintTranslatedAlignedLoadSuccessRound.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_compressed_clint_translated_aligned_load_success_input
    `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s mem waiting trace HRetired /\
    forall info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) ->
      ST.instr_info_compressed info = true /\
      forall half, ST.instr_info_instbits info = bv_zero_extend 32 half ->
        let encoding := rvc_ordinary_load_encoding half in
        let w := rvc_load_width encoding in
        let va := bv_add (read_xreg h (rvc_load_base encoding)) (sext64 (rvc_load_offset encoding)) in
        let cs := hart_csr h in
        let eff := effective_priv cs (hart_priv h) AccLoad in
        rvc_ordinary_load_bits half /\
        is_aligned va w = true /\
        translation_active cs eff = true /\
        (forall fetch_txns tlb ic fetched t_fetch,
          scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
            (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
            (ST.F_RVC half) tlb fetched t_fetch ->
          exists pa tlb' walk,
            translate_addr_direct cfg cs tlb (hart_priv h) AccLoad va walk (TransOk pa tlb') /\
            bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
              walk (sys_ram sys) (sys_ram sys) /\
            scalar_clint_window pa (width_bytes_Z w) /\
            ~ scalar_clint_native_register_rejected pa w /\
            pmp_check (csr_pmp cs) eff pa w AccLoad = true).

Theorem scalar_exact_board_observed_compressed_clint_translated_aligned_load_success_mmio_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_clint_translated_aligned_load_success_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun) as (Hobserve & Hpolicy).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Hobserve, Hpolicy.
  destruct (scalar_exact_board_reachable_observed_retirement_fetch_bits initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace (proj1 Hboundary) Hrun Hobserve)
    as (Hwait & info & fetch_txns & tlb & ic & fetched & t_fetch & Htyped & _ & Horigin).
  destruct (Hpolicy info Htyped) as (Hcompressed & Hpolicy_half).
  destruct Horigin as [(raw & Hbase & _ & _) | (half & _ & Hbits & Hmatching)]; [congruence|].
  destruct (Hpolicy_half half Hbits) as (Hform & Halign & Hactive_page & Htranslated).
  set (w := rvc_load_width (rvc_ordinary_load_encoding half)) in *.
  destruct (Htranslated fetch_txns tlb ic fetched t_fetch Hmatching)
    as (pa & tlb' & walk & Htranslation & Hwalk & Hwindow & Haccept & Hallow).
  destruct Hboundary as ((Hreach & Hcoherent & Hexact) & Hpmm_machine).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & _ & _ & _ & _ & Hpmm).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i) waiting
    final final_mem trace Hexact Hwait Hrun Hobserve) as Hnone.
  assert (Heffective_pmm : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccLoad)).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  destruct (scalar_exact_board_compressed_clint_translated_aligned_load_success_from_fetch
    sys h s (input_step_no i) half tlb ic pa tlb' fetch_txns walk fetched t_fetch
    Hform Hexact Hwait Hnone Hmatching Hcoherent Halign Hactive_page Htranslation Hwalk Hwindow
    Haccept Hstatus Hpaging Hsatp Heffective_pmm Hlegal Hallow)
    as (v & expected & expected_trace & Hprojection & Hresponse & Hsource & Hcanonical &
      Hobserved & Hclock & Hnext & Hcoherent_next & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst expected expected_trace.
  set (value := le_bytes_to_sext64 w (word_to_le_bytes w v)).
  set (h_write := write_xreg (set_icache (set_tlb h tlb') ic) (rvc_load_destination (rvc_ordinary_load_encoding half)) value).
  set (h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 2)) []).
  set (sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys))).
  assert (Hnext_boundary :
      scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys_final h_final final).
  { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm_machine)].
    split.
    - eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hschedule _ _] _].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
    - exact (conj Hcoherent_next Hnext). }
  exists sys_final, h_final,
    (mkHartMacroObservation HRetired (fetch_txns ++ (walk ++ [(BusLoad pa w RData, BusOk v)]))).
  split; [exact Hmemory|]. split; [exact Hnext_boundary|].
  eapply ScalarMmioTraceFromDataRound with (device := Some (BusLoad pa w RData, BusOk v)).
  eapply ScalarDataOutcomeTimer with (sys_data := sys).
  constructor.
  - exact Hsource.
  - eapply scalar_clint_translated_load_timer_effect; [|exact Hresponse].
    now apply scalar_clint_native_load_target_of_decoder.
  - exact Hprojection.
  - reflexivity.
  - now rewrite Hexit, Hwaiting.
  - exact Hclock.
  - exact Hnext_boundary.
Qed.

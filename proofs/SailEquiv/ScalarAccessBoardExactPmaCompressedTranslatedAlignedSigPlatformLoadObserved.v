(** * Observe a compressed aligned translated SIG platform load *)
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
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace PCBridge ClockBridge IrqEquivUpdateFull ICacheBoundary.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredFetchWitness
  ScalarAccessRvcOrdinaryLoadDecode ScalarAccessBoardExactPmaClintTranslatedAlignedLoadSuccessObserved
  ScalarAccessBoardExactPmaTranslatedRangePairLoadBody
  ScalarAccessBoardExactPmaCompressedTranslatedRangePairLoadRound
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformLoadBody
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource
  ScalarAccessBoardExactPmaTranslatedMmioProjection.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_compressed_translated_aligned_sig_platform_load_success_input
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
        w = W4 /\
        is_aligned va w = true /\
        translation_active cs eff = true /\
        (forall fetch_txns tlb ic fetched t_fetch,
          scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
            (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
            (ST.F_RVC half) tlb fetched t_fetch ->
          exists tlb' walk,
            translate_addr_direct cfg cs tlb (hart_priv h) AccLoad va walk
              (TransOk scalar_sig_platform_load_pa tlb') /\
            pmp_check (csr_pmp cs) eff scalar_sig_platform_load_pa W4 AccLoad = true /\
            bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk
              (sys_ram sys) (sys_ram sys)).

Theorem scalar_exact_board_observed_compressed_translated_aligned_sig_platform_load_success
    `{FloatOps} initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_compressed_translated_aligned_sig_platform_load_success_input
    initial_ram disk sectors i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0)) h sys obs h' sys /\
    board_mmio_trace board (macro_bus_trace obs) =
      [scalar_sig_platform_load_txn] /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs) /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final.
Proof.
  intros Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun) as (Hobserve & Hpolicy).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Hobserve, Hpolicy.
  destruct (scalar_exact_board_reachable_observed_retirement_fetch_bits initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace (proj1 Hboundary) Hrun Hobserve)
    as (Hwait & info & fetch_txns & tlb & ic & fetched & t_fetch & Htyped & _ & Horigin).
  destruct (Hpolicy info Htyped) as (Hcompressed & Hpolicy_half).
  destruct Horigin as [(raw & Hbase & _ & _) | (half & _ & Hbits & Hmatching)]; [congruence|].
  destruct (Hpolicy_half half Hbits) as (Hform & Hwidth & Halign & Hactive_page & Htranslated).
  set (w := rvc_load_width (rvc_ordinary_load_encoding half)) in *.
  destruct (Htranslated fetch_txns tlb ic fetched t_fetch Hmatching)
    as (tlb' & walk & Hsource_walk & Hallow & Hwalk).
  rewrite Hwidth in Halign.
  destruct Hboundary as ((Hreach & Hcoherent & Hexact) & Hpmm_machine).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & _ & _ & _ & _ & Hpmm).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i) waiting
    final final_mem trace Hexact Hwait Hrun Hobserve) as Hnone.
  assert (Heffective_pmm : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccLoad)).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hexact) as Hsingle.
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (encoding := rvc_ordinary_load_encoding half).
  set (imm := rvc_load_offset encoding).
  set (rs := rvc_load_base encoding).
  pose proof (scalar_exact_board_translated_aligned_sig_platform_load_body
    h_read sys imm rs walk tlb' Halign Hactive_page Hsource_walk Hallow Hsingle Hwalk
    Hpaging Hsatp Hstatus Hlegal) as Hbody.
  assert (Hbody_width : scalar_exact_board_translated_range_pair_body sys h_read w imm rs tlb'
     (fun bytes data devices =>
       bytes = word_to_le_bytes W4 scalar_sig_platform_load_value /\
       data = walk ++ [scalar_sig_platform_load_txn] /\
       devices = [scalar_sig_platform_load_txn])).
  { rewrite Hwidth. exact Hbody. }
  destruct (scalar_exact_board_compressed_translated_range_pair_load_from_fetch
    sys h s (input_step_no i) half tlb ic tlb' fetch_txns fetched t_fetch _
    Hform Hexact Hwait Hnone Hmatching Hcoherent Heffective_pmm Hbody_width)
    as (bytes & data_trace & devices & expected & expected_trace &
      (-> & -> & ->) & Hprojection & Hsource & Hcanonical &
      Hobserved & Hclock & Hnext & Hcoherent_next & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst expected expected_trace.
  set (bytes := word_to_le_bytes W4 scalar_sig_platform_load_value).
  set (value := le_bytes_to_sext64 w bytes).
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
  set (data_trace := walk ++ [scalar_sig_platform_load_txn]).
  exists sys_final, h_final, (mkHartMacroObservation HRetired (fetch_txns ++ data_trace)).
  split; [exact Hmemory|]. split; [exact Hnext_boundary|].
  split; [exact Hsource|]. split; [exact Hprojection|].
  split; [now rewrite Hexit, Hwaiting|exact Hclock].
Qed.

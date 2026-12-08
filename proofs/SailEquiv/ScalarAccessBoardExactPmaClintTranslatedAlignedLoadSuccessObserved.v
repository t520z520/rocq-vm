(** * Observed retirement of aligned translated CLINT loads *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchTotal.
From RocqVMProofs.SailEquiv Require Import MemComposition SailBridge SailRun SailMacro SailMacroOutcome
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
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPmaCompressedClintWideLoadData.
From RocqVMProofs.SailEquiv Require Import PCBridge ClockBridge IrqEquivUpdateFull ICacheBoundary.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaClintTranslatedAlignedLoadSuccessRound.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Lemma scalar_clint_translated_load_timer_effect sys pa w v :
  scalar_clint_native_load_target pa w ->
  sail_clint_transaction 0x02000000 0xC0000 (BusLoad pa w RData) (sys_clint sys) =
    (BusOk v, sys_clint sys) ->
  scalar_exact_board_timer_effect sys (BusLoad pa w RData, BusOk v) sys.
Proof.
  destruct w; cbn [scalar_clint_native_load_target]; try contradiction.
  - intros (target & ->) Hresponse.
    assert (Hvalue : sail_clint_transaction 0x02000000 0xC0000
      (BusLoad (scalar_clint_word_address target) W4 RData) (sys_clint sys) =
      (BusOk (zext64 (scalar_clint_word_value target (sys_clint sys))), sys_clint sys)).
    { destruct target as [|compare high].
      - cbn [scalar_clint_word_address scalar_clint_word_value].
        assert (Hzext : zext64 (bool_to_bv 32 (clint_get_msip (sys_clint sys) 0)) =
          bool_to_bv 64 (clint_get_msip (sys_clint sys) 0)).
        { destruct (clint_get_msip (sys_clint sys) 0); apply bv_eq; reflexivity. }
        rewrite Hzext. reflexivity.
      - destruct compare, high; reflexivity. }
    replace v with (zext64 (scalar_clint_word_value target (sys_clint sys))) by congruence.
    apply ScalarExactBoardClintWordRead.
  - intros (target & ->) Hresponse.
    assert (Hvalue : sail_clint_transaction 0x02000000 0xC0000
      (BusLoad (scalar_board_clint_w8_load_address target) W8 RData) (sys_clint sys) =
      (BusOk (scalar_board_clint_w8_load_value target (sys_clint sys)), sys_clint sys)).
    { destruct target as [[|]|]; reflexivity. }
    replace v with (scalar_board_clint_w8_load_value target (sys_clint sys)) by congruence.
    destruct target; [apply ScalarExactBoardTimerRead|apply ScalarExactBoardClintMsipWideRead].
Qed.

Definition scalar_exact_board_observed_clint_translated_aligned_load_success_input
    `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info w (signed : bool) rs rd (imm : bv 12),
      let raw := encode_load w signed imm rs rd in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccLoad in
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      let initial := ST.HART_ACTIVE tt in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = raw /\
      (w = W8 -> signed = true) /\
      is_aligned va w = true /\
      translation_active cs eff = true /\
      (forall fetch_txns tlb ic fetched t_fetch,
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic)
          (ST.F_Base raw) tlb fetched t_fetch ->
        exists pa tlb' walk,
          translate_addr_direct cfg cs tlb (hart_priv h) AccLoad va walk (TransOk pa tlb') /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
            walk (sys_ram sys) (sys_ram sys) /\
          scalar_clint_window pa (width_bytes_Z w) /\
          ~ scalar_clint_native_register_rejected pa w /\
          pmp_check (csr_pmp cs) eff pa w AccLoad = true).

Theorem scalar_exact_board_observed_clint_translated_aligned_load_success_mmio_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_clint_translated_aligned_load_success_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & w & signed & rs & rd & imm &
      Htyped & Hcompressed & Hraw & Hwidth & Halign & Hactive_page & Htranslated).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  assert (Hobserve : sail_macro_observes_hart_outcome handle (input_step_no i) false
    s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome. rewrite Hactive.
    eexists. split; [exact Htyped|reflexivity]. }
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info (encode_load w signed imm rs rd)
    (proj1 Hboundary) Hrun Hobserve ltac:(now rewrite Hactive) Hcompressed Hraw)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & _).
  destruct (Htranslated fetch_txns tlb ic fetched t_fetch Hmatching)
    as (pa & tlb' & walk & Htranslation & Hwalk & Hwindow & Haccept & Hallow).
  destruct Hboundary as ((Hreach & Hcoherent & Hexact) & Hpmm_machine).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & _ & _ & _ & _ & Hpmm).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i) waiting
    final final_mem trace Hexact Hwait Hrun Hobserve) as Hnone.
  assert (Heffective_pmm : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccLoad)).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  destruct (scalar_exact_board_clint_translated_aligned_load_success_from_fetch
    sys h s (input_step_no i) w signed imm rs rd tlb ic pa tlb' fetch_txns walk fetched t_fetch
    Hwidth Hexact Hwait Hnone Hmatching Hcoherent Halign Hactive_page Htranslation Hwalk Hwindow
    Haccept Hstatus Hpaging Hsatp Heffective_pmm Hlegal Hallow)
    as (v & expected & expected_trace & Hprojection & Hresponse & Hsource & Hcanonical &
      Hobserved & Hclock & Hnext & Hcoherent_next & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst expected expected_trace.
  set (value := if signed then le_bytes_to_sext64 w (word_to_le_bytes w v)
    else le_bytes_to_word64 (word_to_le_bytes w v)).
  set (h_write := write_xreg (set_icache (set_tlb h tlb') ic) rd value).
  set (h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) []).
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

(** * A boot prefix followed by actual WFI entry, wake and machine timer trap *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness SeqMacroOutcome BoardMmioTrace
  ClockBridge IrqEquivUpdateFull Sv39EquivPmpScan BareFetch ICacheBoundary
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaScheduleComposition ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardWfiIdleSuffix ScalarAccessExactBoardWfiWaitingSchedule
  ScalarAccessExactBoardWfiTimerCompare ScalarAccessExactBoardWfiEntryInterruptReplay
  DirectRelaxedBoard ScalarAccessBoardExactPmaSourceLabelledRelaxed WfiEquiv_ActiveBody.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_wfi_entry_timer_interrupt_after_prefix `{FloatOps}
    admissible sys0 h0 s0 inputs rounds outcomes observations sys h s step_no :
  let board := sail_rva20s64_board_config 0x80000000 in
  let mem0 := mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let clock := clint_tick (sys_clint sys) in
  let compare := clint_get_mtimecmp clock 0%nat in
  let sampled_time := Z.max (bv_unsigned (clint_mtime clock)) (bv_unsigned compare) in
  let count := scalar_clint_ticks_until_mtip clock 0%nat in
  let suffix := (repeat HWfiIdle count ++ [HWfiWake]) ++
    [HTrap true (interrupt_code IrqMTimer) (Z_to_bv 64 0)] in
  sail_macro_schedule (sail_scalar_physical_effects board) admissible s0 mem0 inputs rounds s mem ->
  sail_schedule_outcomes (sail_scalar_physical_effects board) s0 mem0 inputs rounds outcomes ->
  scalar_exact_board_source_labelled_schedule sys0 h0 observations sys h ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  hart_priv h = PrivM ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  is_aligned (hart_pc h) W2 = true ->
  (exists fetched actual_trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (sampled, mem) (ST.F_Base wfi_base_word) (fetched, mem) actual_trace) ->
  scalar_pmp_slot16_round_safe 0x80000000 (sail_board_macro_input 0x80000000 sys step_no false) s mem ->
  scalar_pmp_slot16_not_tor_locked s ->
  csr_mie (hart_csr h) = Z_to_bv 64 128 ->
  bv_bit (csr_mstatus (hart_csr h)) mstatus_MIE_bit = true ->
  bv_bit (csr_mideleg (hart_csr h)) 7 = false ->
  (bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1) ->
  bv_bit (csr_mstatus (hart_csr h)) 39 = false ->
  bv_bit (csr_mstatus (hart_csr h)) 38 = false ->
  legalize_epc (bv_add_Z (hart_pc h) 4) = bv_add_Z (hart_pc h) 4 ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  (sampled_time + 1 < 2 ^ 64 \/ bv_unsigned compare = 0) ->
  exists suffix_inputs suffix_rounds txns sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s0 mem0
      (inputs ++ suffix_inputs) (rounds ++ suffix_rounds) (outcomes ++ (HWfiEntered :: suffix)) /\
    scalar_exact_board_source_labelled_schedule sys0 h0
      (observations ++ ((mkHartMacroObservation HWfiEntered txns, board_mmio_trace board txns) ::
        map (fun result => (mkHartMacroObservation result [], [])) suffix)) sysf hf /\
    map input_step_no (inputs ++ suffix_inputs) =
      map input_step_no inputs ++ scalar_wfi_idle_step_numbers (S (S (S count))) step_no /\
    map input_mtime (inputs ++ suffix_inputs) =
      map input_mtime inputs ++ scalar_wfi_sampled_times (S (S (S count))) (sys_clint sys) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    R_scalar_exact_board_boundary 0x80000000 sysf hf sf.
Proof.
  intros board mem0 mem sampled clock compare sampled_time count suffix Hschedule Houtcomes Hobs
    Hboundary Hactive Hnone Hpriv Hpaging Hsatp Hlegal Hcoherent Haligned Hfetch Hround Hslot Hmie
    Hglobal Hdeleg Hvec H39 H38 Hepc Hsd Hrange.
  destruct (scalar_exact_board_wfi_entry_then_machine_timer_interrupt sys h s step_no Hboundary
    Hactive Hnone Hpriv Hpaging Hsatp Hlegal Hcoherent Haligned Hfetch Hround Hslot Hmie
    Hglobal Hdeleg Hvec H39 H38 Hepc Hsd Hrange)
    as (suffix_inputs & suffix_rounds & txns & sysf & hf & sf & Hsuffix & Hlabels & Hnumber & Htime
      & Hrelaxed & Hfinal).
  exists suffix_inputs, suffix_rounds, txns, sysf, hf, sf.
  split; [eapply sail_macro_schedule_app_outcomes; eassumption|].
  split; [eapply scalar_exact_board_source_labelled_schedule_app; eassumption|].
  split; [rewrite map_app; now rewrite Hnumber|].
  split; [rewrite map_app; now rewrite Htime|].
  split; [|exact Hfinal].
  eapply rt_trans; [eapply scalar_exact_board_source_labelled_schedule_in_relaxed_board;
    exact Hobs|exact Hrelaxed].
Qed.

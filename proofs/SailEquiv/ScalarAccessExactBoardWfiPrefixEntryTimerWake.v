(** * A certified boot prefix followed by actual WFI entry and timer wake *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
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
  ScalarAccessExactBoardWfiTimerCompare ScalarAccessExactBoardWfiEntryTimerWake WfiEquiv_ActiveBody.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_wfi_entry_timer_wake_after_certified_prefix `{FloatOps}
    admissible sys0 h0 s0 inputs rounds outcomes observations sys h s step_no :
  let board := sail_rva20s64_board_config 0x80000000 in
  let mem0 := mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let count := scalar_clint_ticks_until_mtip (clint_tick (sys_clint sys)) 0%nat in
  let waiting := repeat HWfiIdle count ++ [HWfiWake] in
  sail_macro_schedule (sail_scalar_physical_effects board) admissible s0 mem0 inputs rounds s mem ->
  sail_schedule_outcomes (sail_scalar_physical_effects board) s0 mem0 inputs rounds outcomes ->
  scalar_exact_board_source_labelled_schedule sys0 h0 observations sys h ->
  Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  (hart_priv h = PrivM \/ hart_priv h = PrivS) ->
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
  exists suffix_inputs suffix_rounds txns sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s0 mem0
      (inputs ++ suffix_inputs) (rounds ++ suffix_rounds) (outcomes ++ (HWfiEntered :: waiting)) /\
    scalar_exact_board_source_labelled_schedule sys0 h0
      (observations ++ ((mkHartMacroObservation HWfiEntered txns, board_mmio_trace board txns) ::
        map (fun result => (mkHartMacroObservation result [], [])) waiting)) sysf hf /\
    map input_step_no (inputs ++ suffix_inputs) =
      map input_step_no inputs ++ scalar_wfi_idle_step_numbers (S (S count)) step_no /\
    map input_mtime (inputs ++ suffix_inputs) =
      map input_mtime inputs ++ scalar_wfi_sampled_times (S (S count)) (sys_clint sys) /\
    R_scalar_exact_board_boundary 0x80000000 sysf hf sf /\
    hart_wait hf = false /\
    sys_clint sysf = Nat.iter (S (S count)) clint_tick (sys_clint sys) /\
    sys_rom sysf = sys_rom sys /\ sys_ram sysf = sys_ram sys /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) (rounds ++ suffix_rounds) /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board mem0 mem sampled count waiting Hschedule Houtcomes Hobs Hsafe Hboundary
    Hactive Hnone Hpriv Hpaging Hsatp Hlegal Hcoherent Haligned Hfetch Hround Hslot Hmie.
  destruct (scalar_exact_board_wfi_entry_then_timer_wake sys h s step_no Hboundary
    Hactive Hnone Hpriv Hpaging Hsatp Hlegal Hcoherent Haligned Hfetch Hround Hslot Hmie)
    as (suffix_inputs & suffix_rounds & txns & sysf & hf & sf & Hsuffix & Hlabels & Hnumber & Htime
      & Hfinal & Hwake & Hclint & Hrom & Hram & Hsafe_suffix & Hslot_final).
  exists suffix_inputs, suffix_rounds, txns, sysf, hf, sf.
  split; [eapply sail_macro_schedule_app_outcomes; eassumption|].
  split; [eapply scalar_exact_board_source_labelled_schedule_app; eassumption|].
  split; [rewrite map_app; now rewrite Hnumber|].
  split; [rewrite map_app; now rewrite Htime|].
  split; [exact Hfinal|]. split; [exact Hwake|]. split; [exact Hclint|].
  split; [exact Hrom|]. split; [exact Hram|].
  split; [apply Forall_app; now split|exact Hslot_final].
Qed.

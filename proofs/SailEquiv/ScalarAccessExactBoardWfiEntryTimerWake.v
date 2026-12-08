(** * Common labels for actual WFI entry followed by the first CLINT timer wake *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailRun ClockBridge ScalarAccessUpdateMip IrqEquivUpdateFull
  SailScalarPhysicalBus SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaWfiStart ScalarAccessSourceBoardMacro
  ScalarAccessExactBoardWfiIdleSuffix
  ScalarAccessExactBoardResetWfiCertified ScalarAccessExactBoardPmpCsrWithWfiEntryReplay
  ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace SailMacro
  SeqMacroOutcome BoardMmioTrace ScalarAccessBoardExactPmaWfiEntry
  ScalarAccessBoardExactPmaSourceLabelledProjection BareFetch ICacheBoundary ScalarAccessPaging
  ScalarPagingProfilePreservation SatpModePreservation PmpAddressPreservation Sv39EquivPmpScan
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiWaitingDisabled
  ScalarAccessExactBoardWfiWaitingSourceProjection ScalarAccessExactBoardWfiTimerCompare
  WfiEquiv_ActiveBody.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_wfi_entry_then_timer_wake `{FloatOps} sys h s step_no :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  (hart_priv h = PrivM \/ hart_priv h = PrivS) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  is_aligned (hart_pc h) W2 = true ->
  (exists fetched actual_trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (sampled, mem) (ST.F_Base wfi_base_word) (fetched, mem) actual_trace) ->
  scalar_pmp_slot16_round_safe 0x80000000 (sail_board_macro_input 0x80000000 sys step_no false) s mem ->
  scalar_pmp_slot16_not_tor_locked s ->
  csr_mie (hart_csr h) = Z_to_bv 64 128 ->
  let count := scalar_clint_ticks_until_mtip (clint_tick (sys_clint sys)) 0%nat in
  let suffix := repeat HWfiIdle count ++ [HWfiWake] in
  exists inputs rounds txns sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem
      inputs rounds (HWfiEntered :: suffix) /\
    scalar_exact_board_source_labelled_schedule sys h
      ((mkHartMacroObservation HWfiEntered txns, board_mmio_trace board txns) ::
        map (fun outcome => (mkHartMacroObservation outcome [], [])) suffix) sysf hf /\
    map input_step_no inputs = scalar_wfi_idle_step_numbers (S (S count)) step_no /\
    map input_mtime inputs = scalar_wfi_sampled_times (S (S count)) (sys_clint sys) /\
    R_scalar_exact_board_boundary 0x80000000 sysf hf sf /\
    hart_wait hf = false /\
    sys_clint sysf = Nat.iter (S (S count)) clint_tick (sys_clint sys) /\
    sys_rom sysf = sys_rom sys /\ sys_ram sysf = sys_ram sys /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board cfg ram mem sampled Hboundary Hwait Hnone Hpriv Hpaging Hsatp Hlegal
    Hcoherent Haligned Hfetch Hsafe Hslot Hmie count suffix.
  destruct (scalar_exact_board_wfi_entry_actual_sampled_fetch sys h s step_no Hboundary
    Hwait Hnone Hpriv Hpaging Hsatp Hlegal Hcoherent Haligned Hfetch)
    as (txns & tlb & ic & s1 & t1 & Hsource_step & Hentry & Hentry_label
      & Hentry_source & Hentry_boundary & _).
  set (h1 := enter_wfi cfg (set_icache (set_tlb h tlb) ic) 4) in *.
  set (sys1 := scalar_source_board_tick (scalar_source_board h1 sys ram)) in *.
  pose proof (Hsafe true s1 mem t1 Hentry) as Hentry_safe.
  assert (Hslot1 : scalar_pmp_slot16_not_tor_locked s1).
  { unfold sail_macro_step in Hentry.
    exact (sail_scalar_trace_preserves_pmp_slot16 board _ _ _ _ _ _
      Hentry Hentry_safe Hslot). }
  assert (Hmie1 : csr_mie (hart_csr h1) = Z_to_bv 64 128) by exact Hmie.
  destruct (scalar_exact_board_wfi_wake_at_compare_labelled sys1 h1 s1 (step_no + 1)
    Hentry_boundary eq_refl Hslot1 Hmie1)
    as (inputs & rounds & sysf & hf & sf & Hsuffix & Hlabels & Hnumbers & Htimes
      & Hfinal & Hawake & Hclint & Hrom & Hram & Htail_safe & Hslot_final).
  assert (Hclint_final : sys_clint sysf = Nat.iter (S (S count)) clint_tick (sys_clint sys)).
  { rewrite Nat.iter_succ_r. exact Hclint. }
  exists (sail_board_macro_input 0x80000000 sys step_no false :: inputs),
    ((true, s1, mem, t1) :: rounds), txns, sysf, hf, sf.
  split; [econstructor; [exact Hentry|exact Hentry_label|exact Hsuffix]|].
  split.
  { refine (ScalarSourceLabelledNext sys h (mkHartMacroObservation HWfiEntered txns)
      sys1 h1 _ sysf hf _ Hlabels).
    exact (conj (or_introl Hsource_step) Hentry_source). }
  split.
  { change (step_no :: map input_step_no inputs =
      step_no :: scalar_wfi_idle_step_numbers (S count) (step_no + 1)).
    now rewrite Hnumbers. }
  split.
  { change (clint_mtime (sys_clint sys) :: map input_mtime inputs =
      clint_mtime (sys_clint sys) ::
        scalar_wfi_sampled_times (S count) (clint_tick (sys_clint sys))).
    now rewrite Htimes. }
  split; [exact Hfinal|]. split; [exact Hawake|]. split; [exact Hclint_final|].
  split; [exact Hrom|]. split; [exact Hram|].
  split; [now constructor|exact Hslot_final].
Qed.

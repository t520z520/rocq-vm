(** * Actual WFI entry, timer wake, and machine timer trap *)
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
  ScalarAccessExactBoardWfiCompareInterruptReplay DirectRelaxedBoard
  ScalarAccessBoardExactPmaSourceLabelledRelaxed
  WfiEquiv_ActiveBody.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_wfi_entry_then_machine_timer_interrupt `{FloatOps} sys h s step_no :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  hart_priv h = PrivM ->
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
  bv_bit (csr_mstatus (hart_csr h)) mstatus_MIE_bit = true ->
  bv_bit (csr_mideleg (hart_csr h)) 7 = false ->
  (bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1) ->
  bv_bit (csr_mstatus (hart_csr h)) 39 = false ->
  bv_bit (csr_mstatus (hart_csr h)) 38 = false ->
  legalize_epc (bv_add_Z (hart_pc h) 4) = bv_add_Z (hart_pc h) 4 ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  let clock := clint_tick (sys_clint sys) in
  let compare := clint_get_mtimecmp clock 0%nat in
  let sampled_time := Z.max (bv_unsigned (clint_mtime clock)) (bv_unsigned compare) in
  (sampled_time + 1 < 2 ^ 64 \/ bv_unsigned compare = 0) ->
  let count := scalar_clint_ticks_until_mtip clock 0%nat in
  let suffix := (repeat HWfiIdle count ++ [HWfiWake]) ++
    [HTrap true (interrupt_code IrqMTimer) (Z_to_bv 64 0)] in
  exists inputs rounds txns sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem
      inputs rounds (HWfiEntered :: suffix) /\
    scalar_exact_board_source_labelled_schedule sys h
      ((mkHartMacroObservation HWfiEntered txns, board_mmio_trace board txns) ::
        map (fun outcome => (mkHartMacroObservation outcome [], [])) suffix) sysf hf /\
    map input_step_no inputs = scalar_wfi_idle_step_numbers (S (S (S count))) step_no /\
    map input_mtime inputs = scalar_wfi_sampled_times (S (S (S count))) (sys_clint sys) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf /\
    R_scalar_exact_board_boundary 0x80000000 sysf hf sf.
Proof.
  intros board cfg ram mem sampled Hboundary Hwait Hnone Hpriv Hpaging Hsatp Hlegal
    Hcoherent Haligned Hfetch Hsafe Hslot Hmie Hglobal Hdeleg Hvec H39 H38 Hepc Hsd
    clock compare sampled_time Hrange count suffix.
  destruct (scalar_exact_board_wfi_entry_actual_sampled_fetch sys h s step_no Hboundary
    Hwait Hnone (or_introl Hpriv) Hpaging Hsatp Hlegal Hcoherent Haligned Hfetch)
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
  destruct (scalar_exact_board_wake_at_compare_then_timer_interrupt sys1 h1 s1 (step_no + 1)
    Hentry_boundary eq_refl Hslot1 Hpriv Hmie1 Hglobal Hdeleg Hrange Hvec H39 H38 Hepc Hsd)
    as (inputs & sysf & hf & rounds & sf & trace & Hsuffix & Hlabels & Hnumbers & Htimes
      & _ & Hfinal).
  set (trap_step := step_no + 1 + Z.of_nat (S count)).
  set (trap_input := sail_board_macro_input 0x80000000 sysf trap_step false).
  set (trap_round := (false, sf, mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf), trace)).
  set (next := apply_trap hf true (interrupt_code IrqMTimer) (Z_to_bv 64 0)) in *.
  set (sys' := scalar_source_board_tick (scalar_source_board next sysf (sys_ram sysf))) in *.
  assert (Hsource : scalar_exact_board_source_labelled_schedule sys h
      ((mkHartMacroObservation HWfiEntered txns, board_mmio_trace board txns) ::
        map (fun outcome => (mkHartMacroObservation outcome [], [])) suffix) sys' next).
  { refine (ScalarSourceLabelledNext sys h (mkHartMacroObservation HWfiEntered txns)
      sys1 h1 _ sys' next _ _).
    - exact (conj (or_introl Hsource_step) Hentry_source).
    - exact Hlabels. }
  exists (sail_board_macro_input 0x80000000 sys step_no false :: inputs ++ [trap_input]),
    ((true, s1, mem, t1) :: rounds ++ [trap_round]), txns, sys', next, sf.
  split.
  { econstructor; [exact Hentry|exact Hentry_label|].
    exact Hsuffix. }
  split; [exact Hsource|]. split.
  { change (step_no :: map input_step_no (inputs ++ [trap_input]) =
      step_no :: scalar_wfi_idle_step_numbers (S (S count)) (step_no + 1)).
    exact (f_equal (cons step_no) Hnumbers). }
  split.
  { change (clint_mtime (sys_clint sys) :: map input_mtime (inputs ++ [trap_input]) =
      clint_mtime (sys_clint sys) :: scalar_wfi_sampled_times (S (S count)) clock).
    exact (f_equal (cons (clint_mtime (sys_clint sys))) Htimes). }
  split; [|exact Hfinal].
  exact (scalar_exact_board_source_labelled_schedule_in_relaxed_board _ _ _ _ _ Hsource).
Qed.

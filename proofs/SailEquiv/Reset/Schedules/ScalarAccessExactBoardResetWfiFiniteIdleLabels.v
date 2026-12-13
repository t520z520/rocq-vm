(** * Common source and generated labels for reset WFI entry and a finite idle suffix *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus
  SailScalarPhysicalBus SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaWfiStart ScalarAccessSourceBoardMacro
  ScalarAccessExactBoardWfiIdleSuffix
  ScalarAccessExactBoardResetWfiCertified ScalarAccessExactBoardPmpCsrWithWfiEntryReplay
  ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace SailMacro
  SeqMacroOutcome BoardMmioTrace ScalarAccessBoardExactPmaWfiEntry
  ScalarAccessBoardExactPmaSourceLabelledProjection BareFetch ICacheBoundary ScalarAccessPaging
  ScalarPagingProfilePreservation SatpModePreservation PmpAddressPreservation
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiWaitingDisabled
  ScalarAccessExactBoardWfiWaitingSourceProjection.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_wfi_schedule_first_admissible {B}
    handle (admissible : macro_input -> ST.regstate -> B -> Prop)
    s mem inputs rounds sf memf :
  sail_macro_schedule handle admissible s mem inputs rounds sf memf ->
  match inputs with
  | [] => True
  | i :: _ => admissible i s mem
  end.
Proof.
  intro Hschedule. destruct Hschedule; [exact I|assumption].
Qed.

Theorem scalar_exact_board_reset_wfi_finite_idle_labels `{FloatOps} count :
  let ram := scalar_exact_board_reset_wfi_image in
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram ∅ 0 in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  exists inputs rounds txns sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem
      inputs rounds (HWfiEntered :: repeat HWfiIdle count) /\
    scalar_exact_board_source_labelled_schedule sys scalar_board_reset_hart
      ((mkHartMacroObservation HWfiEntered txns, board_mmio_trace board txns) ::
        repeat (mkHartMacroObservation HWfiIdle [], []) count) sysf hf /\
    map input_step_no inputs = scalar_wfi_idle_step_numbers (S count) 0 /\
    map input_mtime inputs = scalar_wfi_sampled_times (S count) (sys_clint sys) /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sysf /\
    R_scalar_exact_board_boundary 0x80000000 sysf hf sf /\
    hart_wait hf = true /\ csr_mie (hart_csr hf) = Z_to_bv 64 0 /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros ram board sys s mem.
  destruct (scalar_exact_board_reset_wfi_entry_then_idle ram ∅ 0
    scalar_exact_board_reset_wfi_image_word)
    as (_ & _ & _ & _ & _ & _ & _ & _ & Hfetch & _ & _).
  assert (Hsize : 4 <= 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram ∅ 0 Hsize) as Hboundary0.
  destruct (scalar_exact_board_wfi_entry_actual_sampled_fetch sys scalar_board_reset_hart s 0
    Hboundary0 eq_refl (scalar_board_reset_pending_interrupt_none 0x80000000 ram ∅ 0)
    (or_introl eq_refl) (reset_hart_scalar_paging_profile _ _ _)
    (reset_hart_satp_mode_legal _ _ _) (reset_hart_pmp_addresses_legal _ _ _) (icache_byte_matches_ram_empty ram) eq_refl Hfetch)
    as (txns & tlb & ic & s1 & t1 & Hsource_step & Hentry & Hentry_label
      & Hsource & Hboundary & _).
  set (h1 := enter_wfi (board_to_platform_cfg board 0)
    (set_icache (set_tlb scalar_board_reset_hart tlb) ic) 4) in *.
  set (sys1 := scalar_source_board_tick (scalar_source_board h1 sys ram)) in *.
  pose proof (scalar_pmp_slot16_not_tor_locked_exact_board_reset 0x80000000) as Hreset_slot.
  destruct (scalar_exact_board_reset_wfi_has_certified_schedule ram ∅ 0
    scalar_exact_board_reset_wfi_image_word)
    as (tlb' & ic' & s1' & s2' & t1' & t2' & Hcertified & _).
  assert (Hphases : scalar_exact_board_pmp_csr_or_wfi_entry_phases ram ∅ 0
    (sail_board_macro_input 0x80000000 sys 0 false) s mem).
  { exact (scalar_wfi_schedule_first_admissible _ _ _ _ _ _ _ _ Hcertified). }
  assert (Hsafe : scalar_pmp_slot16_round_safe 0x80000000
    (sail_board_macro_input 0x80000000 sys 0 false) s mem).
  { destruct Hphases as [Hcovered | Henter].
    - exact (proj2 (ScalarAccessExactBoardPmpCsrWithWfiEntryReplay.scalar_exact_board_pmp_csr_or_wait_or_interrupt_certificate
        ram ∅ 0 _ _ _ Hcovered Hreset_slot)).
    - exact (proj2 (scalar_exact_board_wfi_entry_phases_supply_certificate _ _ _ Henter)). }
  pose proof (Hsafe true s1 mem t1 Hentry) as Hentry_safe.
  assert (Hslot1 : scalar_pmp_slot16_not_tor_locked s1).
  { unfold sail_macro_step in Hentry.
    exact (sail_scalar_trace_preserves_pmp_slot16 board _ _ _ _ _ _
      Hentry Hentry_safe Hreset_slot). }
  destruct (scalar_exact_board_wfi_waiting_disabled_replay 0x80000000 count
    sys1 h1 s1 1 Hboundary eq_refl eq_refl Hslot1)
    as (inputs & rounds & sysf & hf & sf & Hidle & Hwaiting & Hnumbers & Htimes
      & Hsteps & Hfinal & Hwait & Hmie & Htail_safe & Hslot).
  pose proof (scalar_exact_board_wfi_waiting_schedule_projects_labels
    sys1 h1 inputs _ sysf hf Hwaiting) as Hlabels.
  assert (Hobservations : forall n,
    map (fun result => (mkHartMacroObservation result [], ([] : list BusTxn)))
      (repeat HWfiIdle n) = repeat (mkHartMacroObservation HWfiIdle [], []) n).
  { induction n as [|n IH]; [reflexivity|]. simpl. now rewrite IH. }
  rewrite Hobservations in Hlabels.
  exists (sail_board_macro_input 0x80000000 sys 0 false :: inputs),
    ((true, s1, mem, t1) :: rounds), txns, sysf, hf, sf.
  split; [econstructor; [exact Hentry|exact Hentry_label|exact Hidle]|].
  split.
  { refine (ScalarSourceLabelledNext sys scalar_board_reset_hart
      (mkHartMacroObservation HWfiEntered txns) sys1 h1 _ sysf hf _ Hlabels).
    exact (conj (or_introl Hsource_step) Hsource). }
  split.
  { change (0 :: map input_step_no inputs = 0 :: scalar_wfi_idle_step_numbers count 1).
    now rewrite Hnumbers. }
  split.
  { change (clint_mtime (sys_clint sys) :: map input_mtime inputs =
      clint_mtime (sys_clint sys) :: scalar_wfi_sampled_times count (clint_tick (sys_clint sys))).
    now rewrite Htimes. }
  split; [eapply rt_trans; eassumption|].
  split; [exact Hfinal|]. split; [exact Hwait|]. split; [exact Hmie|].
  split; [now constructor|exact Hslot].
Qed.

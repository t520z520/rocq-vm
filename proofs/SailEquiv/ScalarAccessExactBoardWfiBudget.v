(** * Exact WFI schedules with a finite execution budget and a pending wake *)
From Stdlib Require Import List PeanoNat Arith.Compare_dec ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness SeqMacroOutcome
  ScalarAccessBoardExactPmaBoundary ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessExactBoardWfiIdleSuffix ScalarAccessExactBoardWfiWaitingSchedule
  ScalarAccessExactBoardWfiPendingSchedule ScalarAccessExactBoardWfiQuietSchedule
  ScalarAccessExactBoardWfiTimerCompare ScalarAccessExactBoardWfiTimerWake.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_wfi_pending_replay_with_budget `{FloatOps}
    ram_size fuel first_pending sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let count := Nat.min fuel (S first_pending) in
  let labels := repeat HWfiIdle (Nat.min fuel first_pending) ++
    if Nat.ltb first_pending fuel then [HWfiWake] else [] in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  (forall n, (n < first_pending)%nat ->
    scalar_wfi_sample_pending (hart_csr h) (sys_sig sys) (sys_clint sys) n = Z_to_bv 64 0) ->
  scalar_wfi_sample_pending (hart_csr h) (sys_sig sys) (sys_clint sys) first_pending <> Z_to_bv 64 0 ->
  exists inputs rounds sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem inputs rounds labels /\
    scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf /\
    map input_step_no inputs = scalar_wfi_idle_step_numbers count step_no /\
    map input_mtime inputs = scalar_wfi_sampled_times count (sys_clint sys) /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sysf /\
    R_scalar_exact_board_boundary ram_size sysf hf sf /\
    hart_wait hf = Nat.leb fuel first_pending /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board mem count labels Hboundary Hwait Hslot Hquiet Hpending.
  unfold count, labels. clear count labels.
  destruct (le_lt_dec fuel first_pending) as [Hfuel | Hfuel].
  - assert (Hlength : (fuel <= S first_pending)%nat) by (clear - Hfuel; lia).
    assert (Hltb : Nat.ltb first_pending fuel = false) by (apply Nat.ltb_ge; exact Hfuel).
    assert (Hleb : Nat.leb fuel first_pending = true) by (apply Nat.leb_le; exact Hfuel).
    rewrite (Nat.min_l fuel first_pending Hfuel), (Nat.min_l fuel (S first_pending) Hlength),
      Hltb, Hleb, app_nil_r.
    assert (Hquiet_fuel : forall n, (n < fuel)%nat ->
      scalar_wfi_sample_pending (hart_csr h) (sys_sig sys) (sys_clint sys) n = Z_to_bv 64 0).
    { intros n Hn. apply Hquiet. clear - Hn Hfuel. lia. }
    destruct (scalar_exact_board_wfi_quiet_replay ram_size fuel sys h s step_no
      Hboundary Hwait Hslot Hquiet_fuel)
      as (inputs & rounds & sysf & hf & sf & Hsail & Hsource & Hnumbers & Htimes
        & Hsteps & Hfinal & _ & Hfinal_wait & Htraces & Hfinal_slot).
    exists inputs, rounds, sysf, hf, sf.
    exact (conj Hsail (conj Hsource (conj Hnumbers (conj Htimes (conj Hsteps
      (conj Hfinal (conj Hfinal_wait (conj Htraces Hfinal_slot)))))))).
  - assert (Hlength : (S first_pending <= fuel)%nat) by (clear - Hfuel; lia).
    assert (Hltb : Nat.ltb first_pending fuel = true) by (apply Nat.ltb_lt; exact Hfuel).
    assert (Hleb : Nat.leb fuel first_pending = false) by (apply Nat.leb_gt; exact Hfuel).
    rewrite (Nat.min_r fuel first_pending) by (clear - Hfuel; lia).
    rewrite (Nat.min_r fuel (S first_pending) Hlength), Hltb, Hleb.
    exact (scalar_exact_board_wfi_first_pending_wake ram_size first_pending sys h s step_no
      Hboundary Hwait Hslot Hquiet Hpending).
Qed.

Theorem scalar_exact_board_wfi_timer_replay_with_budget `{FloatOps}
    ram_size fuel sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let first_pending := scalar_clint_ticks_until_mtip (sys_clint sys) 0%nat in
  let count := Nat.min fuel (S first_pending) in
  let labels := repeat HWfiIdle (Nat.min fuel first_pending) ++
    if Nat.ltb first_pending fuel then [HWfiWake] else [] in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  csr_mie (hart_csr h) = Z_to_bv 64 128 ->
  exists inputs rounds sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem inputs rounds labels /\
    scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf /\
    map input_step_no inputs = scalar_wfi_idle_step_numbers count step_no /\
    map input_mtime inputs = scalar_wfi_sampled_times count (sys_clint sys) /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sysf /\
    R_scalar_exact_board_boundary ram_size sysf hf sf /\
    hart_wait hf = Nat.leb fuel first_pending /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board mem first_pending count labels Hboundary Hwait Hslot Hmie.
  destruct (scalar_clint_first_mtip (sys_clint sys) 0%nat) as [Hquiet Hwake].
  change (forall n, (n < first_pending)%nat ->
    clint_get_mtip (Nat.iter n clint_tick (sys_clint sys)) 0%nat = false) in Hquiet.
  change (clint_get_mtip (Nat.iter first_pending clint_tick (sys_clint sys)) 0%nat = true) in Hwake.
  apply (scalar_exact_board_wfi_pending_replay_with_budget ram_size fuel first_pending sys h s step_no
    Hboundary Hwait Hslot).
  - intros n Hn. unfold scalar_wfi_sample_pending.
    rewrite pending_interrupts_only_machine_timer by exact Hmie.
    change (Z_to_bv 64 (if clint_get_mtip (Nat.iter n clint_tick (sys_clint sys)) 0%nat
      then 128 else 0) = Z_to_bv 64 0).
    now rewrite Hquiet by exact Hn.
  - unfold scalar_wfi_sample_pending.
    rewrite pending_interrupts_only_machine_timer by exact Hmie.
    change (Z_to_bv 64 (if clint_get_mtip (Nat.iter first_pending clint_tick (sys_clint sys)) 0%nat
      then 128 else 0) <> Z_to_bv 64 0).
    rewrite Hwake. intro Hzero.
    apply (f_equal bv_unsigned) in Hzero. change (128 = 0) in Hzero. discriminate Hzero.
Qed.

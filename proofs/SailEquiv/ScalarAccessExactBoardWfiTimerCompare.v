(** * Exact first WFI timer wake from the CLINT counter and compare registers *)
From Stdlib Require Import List ZArith PeanoNat Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs MacroSchedule
  SeqMacroOutcome ScheduledOutcomeUniqueness ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaWfiIdle ScalarAccessBoardExactPmaWfiWake
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardWfiWaitingBoundaryCertificate ScalarAccessExactBoardWfiIdleSuffix
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiWaitingSourceProjection
  ScalarAccessExactBoardWfiTimerSchedule.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_ticks_until_compare (st : ClintState) (deadline : word64) : nat :=
  Z.to_nat (bv_unsigned deadline - bv_unsigned (clint_mtime st)).

Definition scalar_clint_ticks_until_mtip (st : ClintState) (hid : nat) : nat :=
  scalar_ticks_until_compare st (clint_get_mtimecmp st hid).

Lemma scalar_clint_iter_mtimecmp st hid n :
  clint_get_mtimecmp (Nat.iter n clint_tick st) hid = clint_get_mtimecmp st hid.
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (clint_get_mtimecmp (Nat.iter n clint_tick st) hid = clint_get_mtimecmp st hid).
  exact IH.
Qed.

Lemma scalar_clint_iter_mtime_unsigned st n :
  bv_unsigned (clint_mtime st) + Z.of_nat n < 2 ^ 64 ->
  bv_unsigned (clint_mtime (Nat.iter n clint_tick st)) =
    bv_unsigned (clint_mtime st) + Z.of_nat n.
Proof.
  induction n as [|n IH]; intro Hrange.
  - cbn [Nat.iter Z.of_nat]. now rewrite Z.add_0_r.
  - rewrite Nat2Z.inj_succ in Hrange |- *.
    change (bv_unsigned (bv_add_Z (clint_mtime (Nat.iter n clint_tick st)) 1) =
      bv_unsigned (clint_mtime st) + Z.succ (Z.of_nat n)).
    rewrite bv_add_Z_unsigned, IH by lia.
    rewrite bv_wrap_small.
    + lia.
    + change (0 <= bv_unsigned (clint_mtime st) + Z.of_nat n + 1 < 2 ^ 64).
      pose proof (proj1 (bv_unsigned_in_range 64 (clint_mtime st))) as Hnonneg.
      lia.
Qed.

Lemma scalar_timer_first_compare st deadline :
  let count := scalar_ticks_until_compare st deadline in
  (forall n, (n < count)%nat ->
    bool_decide (bv_unsigned deadline <=
      bv_unsigned (clint_mtime (Nat.iter n clint_tick st))) = false) /\
  bool_decide (bv_unsigned deadline <=
    bv_unsigned (clint_mtime (Nat.iter count clint_tick st))) = true.
Proof.
  unfold scalar_ticks_until_compare.
  remember (bv_unsigned deadline) as compare.
  remember (bv_unsigned (clint_mtime st)) as time.
  destruct (Z_le_gt_dec compare time) as [Hready|Hwaiting].
  - assert (Hnow : Z.to_nat (compare - time) = O) by lia.
    rewrite Hnow. split; [intros n Hn; lia|].
    apply bool_decide_true.
    change (compare <= bv_unsigned (clint_mtime st)).
    now rewrite <- Heqtime.
  - pose proof (bv_unsigned_in_range 64 deadline) as Hbound.
    rewrite <- Heqcompare in Hbound.
    change (0 <= compare < 2 ^ 64) in Hbound.
    assert (Hcount : Z.of_nat (Z.to_nat (compare - time)) = compare - time).
    { apply Z2Nat.id. lia. }
    split.
    + intros n Hn. apply Nat2Z.inj_lt in Hn. rewrite Hcount in Hn.
      apply bool_decide_false.
      rewrite scalar_clint_iter_mtime_unsigned by (rewrite <- Heqtime; lia).
      rewrite <- Heqtime. lia.
    + apply bool_decide_true.
      rewrite scalar_clint_iter_mtime_unsigned by (rewrite <- Heqtime, Hcount; lia).
      rewrite <- Heqtime, Hcount. lia.
Qed.

Lemma scalar_clint_first_mtip st hid :
  let count := scalar_clint_ticks_until_mtip st hid in
  (forall n, (n < count)%nat ->
    clint_get_mtip (Nat.iter n clint_tick st) hid = false) /\
  clint_get_mtip (Nat.iter count clint_tick st) hid = true.
Proof.
  unfold scalar_clint_ticks_until_mtip, clint_get_mtip.
  destruct (scalar_timer_first_compare st (clint_get_mtimecmp st hid)) as [Hquiet Hwake].
  split.
  - intros n Hn. rewrite scalar_clint_iter_mtimecmp. now apply Hquiet.
  - now rewrite scalar_clint_iter_mtimecmp.
Qed.

Theorem scalar_exact_board_wfi_wake_at_compare `{FloatOps}
    ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let count := scalar_clint_ticks_until_mtip (sys_clint sys) 0%nat in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  csr_mie (hart_csr h) = Z_to_bv 64 128 ->
  exists inputs rounds sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem
      inputs rounds (repeat HWfiIdle count ++ [HWfiWake]) /\
    scalar_exact_board_source_waiting_schedule ram_size sys h inputs
      (repeat HWfiIdle count ++ [HWfiWake]) sysf hf /\
    map input_step_no inputs = scalar_wfi_idle_step_numbers (S count) step_no /\
    map input_mtime inputs = scalar_wfi_sampled_times (S count) (sys_clint sys) /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sysf /\
    R_scalar_exact_board_boundary ram_size sysf hf sf /\
    hart_wait hf = false /\
    sys_clint sysf = Nat.iter (S count) clint_tick (sys_clint sys) /\
    sys_rom sysf = sys_rom sys /\ sys_ram sysf = sys_ram sys /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board mem count Hboundary Hwait Hslot Hmie.
  destruct (scalar_clint_first_mtip (sys_clint sys) 0%nat) as [Hquiet Hwake].
  destruct (scalar_exact_board_wfi_first_timer_wake ram_size count sys h s step_no
    Hboundary Hwait Hslot Hmie Hquiet Hwake)
    as (inputs & rounds & sysf & hf & sf & Hsail & Hsource & Hnumbers & Htimes
      & Hpath & Hfinal & Hawake & Hsafe & Hslot_final).
  assert (Hlength : length inputs = S count).
  { pose proof (f_equal (@length _) Htimes) as Hlength.
    rewrite map_length in Hlength.
    assert (Hsamples : forall n st, length (scalar_wfi_sampled_times n st) = n).
    { induction n as [|n IH]; intro st; [reflexivity|]. simpl. now rewrite IH. }
    now rewrite Hsamples in Hlength. }
  destruct (scalar_exact_board_source_waiting_schedule_physical_state
    _ _ _ _ _ _ _ Hsource) as (Hclint & Hrom & Hram).
  rewrite Hlength in Hclint.
  exists inputs, rounds, sysf, hf, sf.
  split; [exact Hsail|]. split; [exact Hsource|].
  split; [exact Hnumbers|]. split; [exact Htimes|].
  split; [exact Hpath|]. split; [exact Hfinal|].
  split; [exact Hawake|]. split; [exact Hclint|].
  split; [exact Hrom|]. split; [exact Hram|].
  exact (conj Hsafe Hslot_final).
Qed.

Theorem scalar_exact_board_wfi_wake_at_compare_labelled `{FloatOps}
    sys h s step_no :
  let board := sail_rva20s64_board_config 0x80000000 in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let count := scalar_clint_ticks_until_mtip (sys_clint sys) 0%nat in
  let labels := repeat HWfiIdle count ++ [HWfiWake] in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  csr_mie (hart_csr h) = Z_to_bv 64 128 ->
  exists inputs rounds sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem inputs rounds labels /\
    scalar_exact_board_source_labelled_schedule sys h
      (map (fun outcome => (mkHartMacroObservation outcome [], [])) labels) sysf hf /\
    map input_step_no inputs = scalar_wfi_idle_step_numbers (S count) step_no /\
    map input_mtime inputs = scalar_wfi_sampled_times (S count) (sys_clint sys) /\
    R_scalar_exact_board_boundary 0x80000000 sysf hf sf /\
    hart_wait hf = false /\
    sys_clint sysf = Nat.iter (S count) clint_tick (sys_clint sys) /\
    sys_rom sysf = sys_rom sys /\ sys_ram sysf = sys_ram sys /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board mem count labels Hboundary Hwait Hslot Hmie.
  destruct (scalar_exact_board_wfi_wake_at_compare 0x80000000 sys h s step_no
    Hboundary Hwait Hslot Hmie)
    as (inputs & rounds & sysf & hf & sf & Hsail & Hsource & Hnumbers & Htimes
      & _ & Hfinal & Hawake & Hclint & Hrom & Hram & Hsafe & Hslot_final).
  exists inputs, rounds, sysf, hf, sf.
  split; [exact Hsail|].
  split; [exact (scalar_exact_board_wfi_waiting_schedule_projects_labels _ _ _ _ _ _ Hsource)|].
  exact (conj Hnumbers (conj Htimes (conj Hfinal (conj Hawake
    (conj Hclint (conj Hrom (conj Hram (conj Hsafe Hslot_final)))))))).
Qed.

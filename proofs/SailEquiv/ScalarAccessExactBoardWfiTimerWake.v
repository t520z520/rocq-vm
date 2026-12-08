(** * A CLINT timer edge wakes an exact WFI boundary on the next sample *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs MacroSchedule
  IrqEquivTimer SeqMacroOutcome ScheduledOutcomeUniqueness
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaWfiIdle
  ScalarAccessBoardExactPmaWfiWake ScalarAccessSourceBoardMacro
  ScalarAccessExactBoardWfiWaitingBoundaryCertificate ScalarAccessExactBoardWfiWaitingSchedule
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Lemma pending_interrupts_only_machine_timer cs irqs mtime :
  csr_mie cs = Z_to_bv 64 128 ->
  pending_interrupts cs irqs mtime = Z_to_bv 64 (if irq_mtip irqs then 128 else 0).
Proof.
  intro Hmie.
  unfold pending_interrupts. rewrite Hmie.
  apply bv_eq. rewrite bv_and_unsigned.
  change (Z.land (bv_unsigned (get_mip cs irqs mtime)) (Z.shiftl 1 7) =
    bv_unsigned (Z_to_bv 64 (if irq_mtip irqs then 128 else 0))).
  destruct (irq_mtip irqs) eqn:Htimer;
    apply Z.bits_inj_iff'; intros index Hindex;
    rewrite Z.land_spec;
    destruct (Z.eq_dec index 7) as [-> | Hother].
  - change (bv_bit (get_mip cs irqs mtime) 7 && true = true).
    now rewrite get_mip_bit7, Htimer.
  - rewrite (testbit_shiftl_one_other 7 index) by lia.
    change (Z.testbit (bv_unsigned (get_mip cs irqs mtime)) index && false =
      Z.testbit (Z.shiftl 1 7) index).
    rewrite (testbit_shiftl_one_other 7 index) by lia. now rewrite Bool.andb_false_r.
  - change (bv_bit (get_mip cs irqs mtime) 7 && true = false).
    now rewrite get_mip_bit7, Htimer.
  - rewrite (testbit_shiftl_one_other 7 index) by lia.
    change (Z.testbit (bv_unsigned (get_mip cs irqs mtime)) index && false =
      Z.testbit 0 index).
    now rewrite Bool.andb_false_r, Z.testbit_0_l.
Qed.

Theorem scalar_exact_board_wfi_idle_then_timer_wake_labelled `{FloatOps}
    ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  csr_mie (hart_csr h) = Z_to_bv 64 128 ->
  clint_get_mtip (sys_clint sys) 0%nat = false ->
  clint_get_mtip (clint_tick (sys_clint sys)) 0%nat = true ->
  exists inputs rounds sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem
      inputs rounds [HWfiIdle; HWfiWake] /\
    scalar_exact_board_source_waiting_schedule ram_size sys h inputs
      [HWfiIdle; HWfiWake] sysf hf /\
    map input_step_no inputs = [step_no; step_no + 1] /\
    map input_mtime inputs =
      [clint_mtime (sys_clint sys); clint_mtime (clint_tick (sys_clint sys))] /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sysf /\
    R_scalar_exact_board_boundary ram_size sysf hf sf /\
    hart_wait hf = false /\
    sys_clint sysf = clint_tick (clint_tick (sys_clint sys)) /\
    sys_rom sysf = sys_rom sys /\ sys_ram sysf = sys_ram sys /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board mem Hboundary Hwait Hslot Hmie Hbefore Hafter.
  assert (Hquiet : pending_interrupts (hart_csr h) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) = Z_to_bv 64 0).
  { rewrite pending_interrupts_only_machine_timer by exact Hmie.
    change (Z_to_bv 64 (if clint_get_mtip (sys_clint sys) 0%nat then 128 else 0) = Z_to_bv 64 0).
    now rewrite Hbefore. }
  destruct (scalar_exact_board_wfi_idle_macro ram_size sys h s step_no Hboundary Hwait Hquiet)
    as (idle_trace & Hidle_step & Hidle & Hidle_label & Hidle_source & Hidle_boundary).
  set (h1 := tick_waiting_hart h) in *.
  set (sys1 := scalar_source_board_tick (scalar_source_board h1 sys (sys_ram sys))) in *.
  assert (Hwait1 : hart_wait h1 = true) by exact Hwait.
  assert (Hmie1 : csr_mie (hart_csr h1) = Z_to_bv 64 128) by exact Hmie.
  assert (Hpending : pending_interrupts (hart_csr h1) (derive_irqs board sys1 0)
      (clint_mtime (sys_clint sys1)) <> Z_to_bv 64 0).
  { rewrite pending_interrupts_only_machine_timer by exact Hmie1.
    change (Z_to_bv 64 (if clint_get_mtip (clint_tick (sys_clint sys)) 0%nat
      then 128 else 0) <> Z_to_bv 64 0).
    rewrite Hafter. intro Hzero.
    apply (f_equal bv_unsigned) in Hzero. change (128 = 0) in Hzero. discriminate Hzero. }
  destruct (scalar_exact_board_wfi_wake_macro ram_size sys1 h1 _ (step_no + 1)
    Hidle_boundary Hwait1 Hpending)
    as (wake_trace & Hwake_step & Hwake & Hwake_label & Hwake_source & Hwake_boundary).
  pose proof (scalar_exact_board_wfi_boundary_slot16 ram_size sys h s step_no Hboundary Hwait
    _ _ _ _ Hidle) as Hidle_safe.
  pose proof (scalar_exact_board_wfi_boundary_slot16 ram_size sys1 h1 _ (step_no + 1)
    Hidle_boundary Hwait1 _ _ _ _ Hwake) as Hwake_safe.
  pose proof (sail_scalar_trace_preserves_pmp_slot16 board _ _ _ _ _ _
    Hidle Hidle_safe Hslot) as Hidle_slot.
  pose proof (sail_scalar_trace_preserves_pmp_slot16 board _ _ _ _ _ _
    Hwake Hwake_safe Hidle_slot) as Hwake_slot.
  exists [sail_board_macro_input ram_size sys step_no false;
          sail_board_macro_input ram_size sys1 (step_no + 1) false].
  eexists [ (true, _, mem, idle_trace); (false, _, mem, wake_trace) ], _, _, _.
  split.
  { econstructor; [exact Hidle|exact Hidle_label|].
    econstructor; [exact Hwake|exact Hwake_label|constructor]. }
  split.
  { econstructor; [exact Hwait|exact Hidle_step|reflexivity|exact Hidle_source|].
    econstructor; [exact Hwait1|exact Hwake_step|reflexivity|exact Hwake_source|constructor]. }
  split; [reflexivity|]. split; [reflexivity|].
  split; [eapply rt_trans; eassumption|].
  split; [exact Hwake_boundary|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [constructor; [exact Hidle_safe|constructor; [exact Hwake_safe|constructor]]|].
  exact Hwake_slot.
Qed.

Theorem scalar_exact_board_wfi_idle_then_timer_wake `{FloatOps}
    ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  csr_mie (hart_csr h) = Z_to_bv 64 128 ->
  clint_get_mtip (sys_clint sys) 0%nat = false ->
  clint_get_mtip (clint_tick (sys_clint sys)) 0%nat = true ->
  exists inputs rounds sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem
      inputs rounds [HWfiIdle; HWfiWake] /\
    map input_step_no inputs = [step_no; step_no + 1] /\
    map input_mtime inputs =
      [clint_mtime (sys_clint sys); clint_mtime (clint_tick (sys_clint sys))] /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sysf /\
    R_scalar_exact_board_boundary ram_size sysf hf sf /\
    hart_wait hf = false /\
    sys_clint sysf = clint_tick (clint_tick (sys_clint sys)) /\
    sys_rom sysf = sys_rom sys /\ sys_ram sysf = sys_ram sys /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board mem Hboundary Hwait Hslot Hmie Hbefore Hafter.
  destruct (scalar_exact_board_wfi_idle_then_timer_wake_labelled
    ram_size sys h s step_no Hboundary Hwait Hslot Hmie Hbefore Hafter)
    as (inputs & rounds & sysf & hf & sf & Hsail & _ & Hrest).
  exists inputs, rounds, sysf, hf, sf.
  exact (conj Hsail Hrest).
Qed.

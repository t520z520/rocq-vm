(** * First WFI wake with both machine and supervisor timer interrupts enabled *)
From Stdlib Require Import List PeanoNat Arith.Compare_dec ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness SeqMacroOutcome
  IrqEquivTimer IrqEquivSelect IrqEquivSourceMipBridge
  ScalarAccessBoardExactPmaBoundary ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessExactBoardWfiIdleSuffix ScalarAccessExactBoardWfiWaitingSchedule
  ScalarAccessExactBoardWfiPendingSchedule ScalarAccessExactBoardWfiTimerCompare.

Import ListNotations.
Open Scope Z_scope.

Lemma pending_interrupts_only_timers_quiet cs irqs mtime :
  csr_mie cs = Z_to_bv 64 160 ->
  sstc_enabled cs = true ->
  pending_interrupts cs irqs mtime = Z_to_bv 64 0 <->
    irq_mtip irqs = false /\
    bool_decide (bv_unsigned (csr_stimecmp cs) <= bv_unsigned mtime) = false.
Proof.
  intros Hmie Hstce.
  unfold pending_interrupts. rewrite Hmie.
  split.
  - intro Hzero. split.
    + pose proof (f_equal (fun v => bv_bit v 7%N) Hzero) as Hbit.
      cbn beta in Hbit. rewrite bv_bit_and_64 in Hbit.
      change (bv_bit (get_mip cs irqs mtime) 7%N && true = false) in Hbit.
      now rewrite get_mip_bit7, Bool.andb_true_r in Hbit.
    + pose proof (f_equal (fun v => bv_bit v 5%N) Hzero) as Hbit.
      cbn beta in Hbit. rewrite bv_bit_and_64 in Hbit.
      change (bv_bit (get_mip cs irqs mtime) 5%N && true = false) in Hbit.
      now rewrite get_mip_bit5_exact, Hstce, Bool.andb_true_r in Hbit.
  - intros (Hmachine & Hsupervisor).
    apply bv_eq. rewrite bv_and_unsigned.
    change (Z.land (bv_unsigned (get_mip cs irqs mtime))
      (Z.lor (Z.shiftl 1 5) (Z.shiftl 1 7)) = 0).
    apply Z.bits_inj_iff'. intros index Hindex.
    rewrite Z.land_spec, Z.lor_spec, Z.testbit_0_l.
    destruct (Z.eq_dec index 5) as [-> | Hnot5].
    + change (bv_bit (get_mip cs irqs mtime) 5%N && true = false).
      now rewrite get_mip_bit5_exact, Hstce, Hsupervisor.
    + destruct (Z.eq_dec index 7) as [-> | Hnot7].
      * change (bv_bit (get_mip cs irqs mtime) 7%N && true = false).
        now rewrite get_mip_bit7, Hmachine.
      * rewrite (testbit_shiftl_one_other 5 index), (testbit_shiftl_one_other 7 index) by lia.
        apply Bool.andb_false_r.
Qed.

Theorem scalar_exact_board_wfi_wake_at_first_timer_compare `{FloatOps}
    ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let machine := scalar_clint_ticks_until_mtip (sys_clint sys) 0%nat in
  let supervisor := scalar_ticks_until_compare (sys_clint sys) (csr_stimecmp (hart_csr h)) in
  let count := Nat.min machine supervisor in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  csr_mie (hart_csr h) = Z_to_bv 64 160 ->
  sstc_enabled (hart_csr h) = true ->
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
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board mem machine supervisor count Hboundary Hwait Hslot Hmie Hstce.
  destruct (scalar_clint_first_mtip (sys_clint sys) 0%nat) as [Hm_quiet Hm_wake].
  destruct (scalar_timer_first_compare (sys_clint sys) (csr_stimecmp (hart_csr h)))
    as [Hs_quiet Hs_wake].
  apply (scalar_exact_board_wfi_first_pending_wake ram_size count sys h s step_no
    Hboundary Hwait Hslot).
  - intros n Hn. unfold scalar_wfi_sample_pending.
    apply (proj2 (pending_interrupts_only_timers_quiet _ _ _ Hmie Hstce)).
    split.
    + change (clint_get_mtip (Nat.iter n clint_tick (sys_clint sys)) 0%nat = false).
      apply Hm_quiet. exact (Nat.lt_le_trans n count machine Hn (Nat.le_min_l _ _)).
    + apply Hs_quiet. exact (Nat.lt_le_trans n count supervisor Hn (Nat.le_min_r _ _)).
  - intro Hzero. unfold scalar_wfi_sample_pending in Hzero.
    apply (pending_interrupts_only_timers_quiet _ _ _ Hmie Hstce) in Hzero.
    destruct Hzero as (Hm & Hs).
    unfold count in Hm, Hs.
    destruct (le_lt_dec machine supervisor) as [Hm_first | Hs_first].
    + rewrite Nat.min_l in Hm by exact Hm_first.
      change (clint_get_mtip (Nat.iter machine clint_tick (sys_clint sys)) 0%nat = false) in Hm.
      assert (Himpossible : true = false) by exact (eq_trans (eq_sym Hm_wake) Hm).
      discriminate Himpossible.
    + rewrite Nat.min_r in Hs by (clear - Hs_first; lia).
      assert (Himpossible : true = false) by exact (eq_trans (eq_sym Hs_wake) Hs).
      discriminate Himpossible.
Qed.

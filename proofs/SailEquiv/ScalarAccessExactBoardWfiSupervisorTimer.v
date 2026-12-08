(** * Exact WFI wake at the supervisor timer compare deadline *)
From Stdlib Require Import List ZArith PeanoNat Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs MacroSchedule
  SeqMacroOutcome ScheduledOutcomeUniqueness ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaWfiIdle ScalarAccessBoardExactPmaWfiWake
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardWfiWaitingBoundaryCertificate ScalarAccessExactBoardWfiIdleSuffix
  ScalarAccessExactBoardWfiWaitingSchedule IrqEquivSourceMipBridge IrqEquivTimer
  ScalarAccessExactBoardWfiTimerCompare ScalarAccessExactBoardWfiPendingSchedule.

Import ListNotations.
Open Scope Z_scope.

Lemma pending_interrupts_only_supervisor_timer cs irqs mtime :
  csr_mie cs = Z_to_bv 64 32 ->
  sstc_enabled cs = true ->
  pending_interrupts cs irqs mtime = Z_to_bv 64
    (if bool_decide (bv_unsigned (csr_stimecmp cs) <= bv_unsigned mtime) then 32 else 0).
Proof.
  intros Hmie Hstce.
  unfold pending_interrupts. rewrite Hmie.
  apply bv_eq. rewrite bv_and_unsigned.
  change (Z.land (bv_unsigned (get_mip cs irqs mtime)) (Z.shiftl 1 5) =
    bv_unsigned (Z_to_bv 64 (if bool_decide (bv_unsigned (csr_stimecmp cs) <= bv_unsigned mtime) then 32 else 0))).
  destruct (bool_decide (bv_unsigned (csr_stimecmp cs) <= bv_unsigned mtime)) eqn:Htimer;
    apply Z.bits_inj_iff'; intros index Hindex;
    rewrite Z.land_spec;
    destruct (Z.eq_dec index 5) as [-> | Hother].
  - change (bv_bit (get_mip cs irqs mtime) 5 && true = true).
    now rewrite get_mip_bit5_exact, Hstce, Htimer.
  - rewrite (testbit_shiftl_one_other 5 index) by lia.
    change (Z.testbit (bv_unsigned (get_mip cs irqs mtime)) index && false =
      Z.testbit (Z.shiftl 1 5) index).
    rewrite (testbit_shiftl_one_other 5 index) by lia. now rewrite Bool.andb_false_r.
  - change (bv_bit (get_mip cs irqs mtime) 5 && true = false).
    now rewrite get_mip_bit5_exact, Hstce, Htimer.
  - rewrite (testbit_shiftl_one_other 5 index) by lia.
    change (Z.testbit (bv_unsigned (get_mip cs irqs mtime)) index && false =
      Z.testbit 0 index).
    now rewrite Bool.andb_false_r, Z.testbit_0_l.
Qed.

Theorem scalar_exact_board_wfi_wake_at_supervisor_compare `{FloatOps}
    ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let count := scalar_ticks_until_compare (sys_clint sys) (csr_stimecmp (hart_csr h)) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  csr_mie (hart_csr h) = Z_to_bv 64 32 ->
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
  intros board mem count Hboundary Hwait Hslot Hmie Hstce.
  destruct (scalar_timer_first_compare (sys_clint sys) (csr_stimecmp (hart_csr h)))
    as [Hquiet Hwake].
  change (bool_decide (bv_unsigned (csr_stimecmp (hart_csr h)) <=
    bv_unsigned (clint_mtime (Nat.iter count clint_tick (sys_clint sys)))) = true) in Hwake.
  apply (scalar_exact_board_wfi_first_pending_wake ram_size count sys h s step_no
     Hboundary Hwait Hslot).
  - intros n Hn. unfold scalar_wfi_sample_pending.
    rewrite pending_interrupts_only_supervisor_timer by assumption.
    now rewrite Hquiet by exact Hn.
  - unfold scalar_wfi_sample_pending.
    rewrite pending_interrupts_only_supervisor_timer by assumption.
    intro Hzero.
    pose proof (f_equal (fun (b : bool) => Z_to_bv 64 (if b then 32 else 0)) Hwake) as Hactive.
    assert (Hbad : Z_to_bv 64 32 = Z_to_bv 64 0) by exact (eq_trans (eq_sym Hactive) Hzero).
    apply (f_equal bv_unsigned) in Hbad. change (32 = 0) in Hbad. discriminate Hbad.
Qed.

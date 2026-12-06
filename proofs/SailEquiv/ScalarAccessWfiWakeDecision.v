(** * Relate the generated WFI wake decision to source pending interrupts *)
From Stdlib Require Import Bool ZArith.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  MachineRegisterEquiv ClockBridge WfiEquivWake SailIrqUpdate IrqEquivSourceMipBridge
  IrqEquivMipWord IrqEquivTimerProfile IrqEquivPendingMask IrqEquivSelect IrqEquivUpdateFull ScalarAccessSampledNoIrq
  PrivEquiv_MretSretMacro BExtEquiv_Op.

Open Scope Z_scope.

Theorem sail_wfi_should_wake_matches_pending fallback h s irqs mtime :
  let cs := hart_csr h in
  R_hart h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  source_sail_mip_boundary cs irqs mtime s ->
  six_irq_mask (sail_mip_raw s) ->
  exists tr, sail_run (with_registers fallback) (Sail.shouldWakeForInterrupt tt)
    s (bool_decide (pending_interrupts cs irqs mtime <> Z_to_bv 64 0)) s tr.
Proof.
  intros cs Hrel HS Hmip Hmask.
  destruct (R_hart_machine_csrs h s Hrel)
    as [_ _ Hmie _ _ _ _ _ _].
  eapply sail_shouldWakeForInterrupt_exact
    with (mip := get_mip cs irqs mtime) (mie := csr_mie cs).
  - now apply sail_read_mip_word_agrees.
  - exact Hmie.
  - rewrite and_vec64.
    change (@neq_vec 64 (pending_interrupts cs irqs mtime) sail_zero64 =
      bool_decide (pending_interrupts cs irqs mtime <> Z_to_bv 64 0)).
    unfold neq_vec.
    destruct (@eq_vec 64 (pending_interrupts cs irqs mtime) sail_zero64) eqn:Heq.
    + apply eq_vec_true_iff in Heq. cbn. symmetry. apply bool_decide_false.
      unfold sail_zero64 in Heq. congruence.
    + cbn. symmetry. apply bool_decide_true.
      intros Hzero. assert (Hyes : @eq_vec 64 (pending_interrupts cs irqs mtime) sail_zero64 = true)
        by (apply eq_vec_true_iff; exact Hzero).
      congruence.
Qed.

Theorem sail_wfi_sampled_should_wake_matches_pending fallback h s irqs mtime :
  let cs := hart_csr h in
  let sampled := sample_retirement_state s in
  R_hart h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  source_sail_mip_boundary cs irqs mtime s ->
  six_irq_mask (sail_mip_raw s) ->
  exists tr, sail_run (with_registers fallback) (Sail.shouldWakeForInterrupt tt)
    sampled (bool_decide (pending_interrupts cs irqs mtime <> Z_to_bv 64 0)) sampled tr.
Proof.
  intros cs sampled Hrel HS Hmip Hmask.
  apply (sail_wfi_should_wake_matches_pending fallback h sampled irqs mtime).
  - now apply R_hart_sample_retirement.
  - unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
  - now apply scalar_sample_retirement_mip_boundary.
  - unfold sampled, sail_mip_raw. now rewrite sample_retirement_lookup_other by reflexivity.
Qed.

(** * Retirement sampling leaves the interrupt dispatch inputs unchanged *)
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge HartStateEquiv
  IrqEquivTimerProfile IrqEquivSelect IrqEquivSourceMipBridge IrqEquivUpdateFull
  PrivEquiv_MretSretMacro SailScalarPhysicalBus ScalarAccessNoIrqDispatch.

Lemma scalar_sample_retirement_mip_boundary cs irqs mtime s :
  source_sail_mip_boundary cs irqs mtime s ->
  source_sail_mip_boundary cs irqs mtime (sample_retirement_state s).
Proof.
  intro H. destruct H. constructor;
    unfold sail_mip_raw, sail_mip_stce in *;
    rewrite !sample_retirement_lookup_other by reflexivity; assumption.
Qed.

Theorem scalar_sampled_dispatch_none cfg h s mem irqs mtime :
  let sampled := sample_retirement_state s in
  let cs := hart_csr h in
  R_hart h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  source_sail_mip_boundary cs irqs mtime s ->
  six_irq_mask (sail_mip_raw s) ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  exists tr, sail_run (sail_scalar_physical_effects cfg)
    (Sail.dispatchInterrupt (ST.register_lookup ClockBridge.sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) tr.
Proof.
  intros sampled cs Hrel HS Hmip Hmask Hnone.
  apply (sail_scalar_dispatch_interrupt_none cfg h sampled mem irqs mtime).
  - now apply R_hart_sample_retirement.
  - unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
  - now apply scalar_sample_retirement_mip_boundary.
  - unfold sampled, sail_mip_raw. now rewrite sample_retirement_lookup_other by reflexivity.
  - exact Hnone.
Qed.

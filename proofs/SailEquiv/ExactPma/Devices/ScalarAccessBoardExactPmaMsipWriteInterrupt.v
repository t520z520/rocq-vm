(** * Relate an MSIP[0] write to the next machine software interrupt *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import IrqEquivSelect IrqEquivSourceMipBridge
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaMsipStore.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.

Theorem scalar_exact_board_msip0_write_next_msip sys h value :
  let written := scalar_source_write_msip0 sys value in
  let next := scalar_source_board_tick (scalar_source_board h written (sys_ram sys)) in
  irq_msip (derive_irqs board next 0) = (bv_bit value 0 || sail_sig_msip (sys_sig sys))%bool.
Proof.
  intros written next.
  change ((default false (<[0%nat := bv_bit value 0]> (clint_msip_map (sys_clint sys)) !! 0%nat) ||
    sail_sig_msip (sys_sig sys))%bool = (bv_bit value 0 || sail_sig_msip (sys_sig sys))%bool).
  now rewrite lookup_insert_eq.
Qed.

Local Lemma scalar_get_mip_machine_software_bit cs irqs mtime :
  bv_bit (get_mip cs irqs mtime) 3 = irq_msip irqs.
Proof.
  unfold get_mip.
  destruct (sstc_enabled cs), (irq_ssip irqs); cbn beta iota zeta.
  all: repeat rewrite IrqEquivSourceMipBridge.bv_bit_set_bit64 by lia.
  all: reflexivity.
Qed.

Theorem scalar_exact_board_msip0_write_selects_machine_software sys h value :
  let written := scalar_source_write_msip0 sys value in
  let next := scalar_source_board_tick (scalar_source_board h written (sys_ram sys)) in
  let cs := hart_csr h in
  let irqs := derive_irqs board next 0 in
  let now := clint_mtime (sys_clint next) in
  let pending := pending_interrupts cs irqs now in
  bv_bit value 0 = true ->
  bv_bit (csr_mstatus cs) mstatus_MIE_bit = true ->
  bv_bit (csr_mie cs) 3 = true ->
  bv_bit pending 11 = false ->
  bv_bit (csr_mideleg cs) 11 = false ->
  bv_bit (csr_mideleg cs) 3 = false ->
  select_pending_interrupt cs PrivM irqs now = Some IrqMSoftware.
Proof.
  intros written next cs irqs now pending Hbit Hglobal Henabled H11 Hd11 Hd3.
  assert (Hsoftware : bv_bit pending 3 = true).
  { unfold pending, pending_interrupts.
    rewrite bv_bit_and_64, scalar_get_mip_machine_software_bit, Henabled.
    unfold irqs, next, written.
    now rewrite scalar_exact_board_msip0_write_next_msip, Hbit. }
  unfold select_pending_interrupt. cbn beta iota. rewrite Hglobal. cbn iota.
  unfold pick_highest_irq.
  fold pending.
  rewrite !bv_bit_and_64.
  rewrite (bv_bit_not_64 (csr_mideleg cs) 11 ltac:(lia)),
    (bv_bit_not_64 (csr_mideleg cs) 3 ltac:(lia)).
  now rewrite H11, Hsoftware, Hd11, Hd3.
Qed.

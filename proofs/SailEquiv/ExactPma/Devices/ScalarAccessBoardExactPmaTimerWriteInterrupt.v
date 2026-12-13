(** * A written compare value controls the next machine-timer interrupt *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import IrqEquivSelect IrqEquivSourceMipBridge
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaTimerStore.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.

Theorem scalar_exact_board_timer_compare_write_next_mtip sys h value :
  let written := scalar_source_write_mtimecmp0 sys value in
  let next := scalar_source_board_tick (scalar_source_board h written (sys_ram sys)) in
  irq_mtip (derive_irqs board next 0) =
    bool_decide (bv_unsigned value <= bv_unsigned (bv_add_Z (clint_mtime (sys_clint sys)) 1)).
Proof.
  intros written next.
  change (bool_decide (bv_unsigned (default (Z_to_bv 64 (-1))
    (<[0%nat := value]> (clint_mtimecmp_map (sys_clint sys)) !! 0%nat)) <=
    bv_unsigned (bv_add_Z (clint_mtime (sys_clint sys)) 1)) =
    bool_decide (bv_unsigned value <= bv_unsigned (bv_add_Z (clint_mtime (sys_clint sys)) 1))).
  now rewrite lookup_insert_eq.
Qed.

Local Lemma scalar_get_mip_machine_timer_bit cs irqs mtime :
  bv_bit (get_mip cs irqs mtime) 7 = irq_mtip irqs.
Proof.
  unfold get_mip.
  destruct (sstc_enabled cs), (irq_ssip irqs); cbn beta iota zeta.
  all: repeat rewrite IrqEquivSourceMipBridge.bv_bit_set_bit64 by lia.
  all: reflexivity.
Qed.

Theorem scalar_exact_board_timer_compare_write_selects_machine_timer sys h value :
  let written := scalar_source_write_mtimecmp0 sys value in
  let next := scalar_source_board_tick (scalar_source_board h written (sys_ram sys)) in
  let cs := hart_csr h in
  let irqs := derive_irqs board next 0 in
  let now := clint_mtime (sys_clint next) in
  let pending := pending_interrupts cs irqs now in
  bv_unsigned value <= bv_unsigned now ->
  bv_bit (csr_mstatus cs) mstatus_MIE_bit = true ->
  bv_bit (csr_mie cs) 7 = true ->
  bv_bit pending 11 = false ->
  bv_bit pending 3 = false ->
  bv_bit (csr_mideleg cs) 11 = false ->
  bv_bit (csr_mideleg cs) 3 = false ->
  bv_bit (csr_mideleg cs) 7 = false ->
  select_pending_interrupt cs PrivM irqs now = Some IrqMTimer.
Proof.
  intros written next cs irqs now pending Hcompare Hglobal Henabled H11 H3 Hd11 Hd3 Hd7.
  assert (Htimer : bv_bit pending 7 = true).
  { unfold pending, pending_interrupts.
    rewrite bv_bit_and_64, scalar_get_mip_machine_timer_bit, Henabled.
    unfold irqs, next, written.
    rewrite scalar_exact_board_timer_compare_write_next_mtip.
    now rewrite bool_decide_true by exact Hcompare. }
  exact (select_pending_interrupt_mti cs irqs now Hglobal H11 H3 Htimer Hd11 Hd3 Hd7).
Qed.

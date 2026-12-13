From RocqVM.Bus Require Import RAM.
(** Small public facts for proving the next source-side instruction is not
    interrupted after a cold-reset register-writing retirement. *)
From Stdlib Require Import ZArith NArith Bool.
From stdpp Require Import bitvector.definitions decidable.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardInitialBare SailIrqUpdate Sv39EquivPmpScan.

Open Scope Z_scope.

Lemma scalar_source_select_pending_none_mie_zero cs priv irqs mtime :
  csr_mie cs = sail_zero64 ->
  select_pending_interrupt cs priv irqs mtime = None.
Proof.
  intro Hmie.
  assert (Hzero_r : forall x : word64, bv_and x sail_zero64 = sail_zero64).
  { intros x. apply bv_eq. rewrite bv_and_unsigned.
    change (Z.land (bv_unsigned x) 0 = 0). apply Z.land_0_r. }
  assert (Hzero_l : forall x : word64, bv_and sail_zero64 x = sail_zero64).
  { intros x. apply bv_eq. rewrite bv_and_unsigned.
    change (Z.land 0 (bv_unsigned x) = 0). apply Z.land_0_l. }
  unfold select_pending_interrupt, pending_interrupts.
  rewrite Hmie, Hzero_r, !Hzero_l.
  destruct priv; cbn beta iota zeta;
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end);
    reflexivity.
Qed.

(** The source fetch conditions at the successor of a four-byte reset write. *)
Lemma scalar_exact_board_reset_register_successor_fetch_facts filled rd value :
  let reset := scalar_board_reset_hart in
  let next := retire_to
    (write_xreg (set_icache (set_tlb reset (hart_tlb reset)) filled) rd value)
    (bv_add_Z (hart_pc reset) 4) in
  hart_pc next = Z_to_bv 64 0x80000004 /\
  hart_wait next = false /\
  hart_priv next = PrivM /\
  translation_active (hart_csr next) (hart_priv next) = false /\
  sv39_pmp_addresses_legal (csr_pmp (hart_csr next)) /\
  Z.rem (bv_unsigned (hart_pc next)) 4 = 0 /\
  range_contains 0x80000000 0x80000000 (hart_pc next) W4 = true /\
  pmp_check (csr_pmp (hart_csr next)) (hart_priv next) (hart_pc next) W4 AccFetch = true /\
  (forall irqs mtime,
    select_pending_interrupt (hart_csr next) (hart_priv next) irqs mtime = None).
Proof.
  cbv zeta.
  unfold retire_to, write_xreg.
  destruct (bool_decide (bv_unsigned rd = 0));
    repeat split; try reflexivity;
    first [apply sv39_pmp_addresses_legal_init
      | apply scalar_source_select_pending_none_mie_zero; reflexivity
      | vm_compute; reflexivity].
Qed.

(** Source-side continuation facts after the exact cold LUI; C.ADDI pair. *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart CSR Sv39 PMP Decode.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardInitialBare ScalarAccessExactBoardResetRegisterSuccessorFetch
  RvcAddiComposition Sv39EquivPmpScan.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_lui_c_addi_source_facts
    filled (rd_lui : reg_id) (value : word64)
    (half : word16) (body : RvcIntegerBody) (rd_addi : reg_id) :
  let reset := scalar_board_reset_hart in
  let h1 := retire_to
    (write_xreg (set_icache (set_tlb reset (hart_tlb reset)) filled)
      rd_lui value) (bv_add_Z (hart_pc reset) 4) in
  let ic := icache_insert_half (hart_icache h1) (hart_pc h1) half in
  let h2 := set_sbuf
    (retire_rvc_body h1 body rd_addi (hart_tlb h1) ic) [] in
  hart_pc h2 = Z_to_bv 64 0x80000006 /\
  hart_wait h2 = false /\
  hart_priv h2 = PrivM /\
  translation_active (hart_csr h2) (hart_priv h2) = false /\
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h2)) /\
  Z.rem (bv_unsigned (hart_pc h2)) 4 = 2 /\
  range_contains 0x80000000 0x80000000 (hart_pc h2) W2 = true /\
  pmp_check (csr_pmp (hart_csr h2)) (hart_priv h2)
    (hart_pc h2) W2 AccFetch = true /\
  (forall irqs mtime,
    select_pending_interrupt (hart_csr h2) (hart_priv h2) irqs mtime = None).
Proof.
  intros reset h1 ic h2.
  pose proof (scalar_exact_board_reset_register_successor_fetch_facts
    filled rd_lui value) as Hfirst.
  cbv zeta in Hfirst.
  destruct Hfirst as
    (Hpc1 & Hwait1 & Hpriv1 & Hbare1 & Hlegal1 & _Halign1 & _Hrange1 & _Hpmp1 & _Hirq1).
  assert (Hpc2 : hart_pc h2 = Z_to_bv 64 0x80000006).
  { unfold h2, retire_rvc_body, retire_to.
    change (bv_add_Z (hart_pc h1) 2 = Z_to_bv 64 0x80000006).
    change (hart_pc h1 = Z_to_bv 64 0x80000004) in Hpc1.
    rewrite Hpc1. reflexivity. }
  assert (Hwait2 : hart_wait h2 = false).
  { unfold h2, retire_rvc_body, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd_addi = 0)); exact Hwait1. }
  assert (Hpriv2 : hart_priv h2 = PrivM).
  { unfold h2, retire_rvc_body, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd_addi = 0)); exact Hpriv1. }
  assert (Hpmp2 : csr_pmp (hart_csr h2) = csr_pmp (hart_csr h1)).
  { unfold h2, retire_rvc_body, retire_to, write_xreg,
      bump_counters, bump_counters_with, set_counters.
    destruct (bool_decide (bv_unsigned rd_addi = 0)); reflexivity. }
  split; [exact Hpc2|].
  split; [exact Hwait2|].
  split; [exact Hpriv2|].
  split.
  - rewrite Hpriv2. reflexivity.
  - split; [rewrite Hpmp2; exact Hlegal1|].
    split; [rewrite Hpc2; reflexivity|].
    split; [rewrite Hpc2; reflexivity|].
    split.
    + rewrite Hpmp2, Hpriv2, Hpc2.
      unfold h1, reset, retire_to, write_xreg.
      destruct (bool_decide (bv_unsigned rd_lui = 0)); reflexivity.
    + intros irqs mtime.
      apply scalar_source_select_pending_none_mie_zero.
      assert (Hmie : csr_mie (hart_csr h2) = csr_mie (hart_csr h1)).
      { unfold h2, retire_rvc_body, retire_to, write_xreg,
          bump_counters, bump_counters_with, set_counters.
        destruct (bool_decide (bv_unsigned rd_addi = 0)); reflexivity. }
      rewrite Hmie.
      unfold h1, retire_to, write_xreg.
      destruct (bool_decide (bv_unsigned rd_lui = 0)); reflexivity.
Qed.

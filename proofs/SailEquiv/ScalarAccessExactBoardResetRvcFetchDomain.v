(** Generic exact-reset fetch permissions for PCs inside the reset RAM window. *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart CSR PMP.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardInitialBare PmpEquiv.

Open Scope Z_scope.

Local Definition reset_ram_base : Z := 0x80000000.
Local Definition reset_ram_limit : Z := 0x100000000.

Lemma scalar_reset_machine_pmp_fetch_any_width (pc : paddr) (w : AccessWidth) :
  pmp_check (csr_pmp (hart_csr scalar_board_reset_hart)) PrivM pc w AccFetch = true.
Proof.
  rewrite pmp_check_all_off; [reflexivity|].
  intros i. reflexivity.
Qed.

Lemma scalar_reset_rvc_aligned_pc_in_ram (pc : paddr) :
  reset_ram_base <= bv_unsigned pc < reset_ram_limit ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  range_contains reset_ram_base 0x80000000 pc W4 = true.
Proof.
  intros Hbounds Halign.
  unfold range_contains.
  apply bool_decide_eq_true_2.
  split; [lia|].
  assert (Hmod : bv_unsigned pc mod 4 = 0).
  { rewrite <- Z.rem_mod_nonneg; [exact Halign| |lia].
    apply bv_unsigned_in_range. }
  pose proof (Z.div_mod (bv_unsigned pc) 4 ltac:(lia)) as Hdecomp.
  rewrite Hmod in Hdecomp.
  unfold reset_ram_base, reset_ram_limit in *.
  change (bv_unsigned pc + 4 <= 0x100000000).
  lia.
Qed.

Lemma scalar_reset_rvc_residue_two_pc_in_ram (pc : paddr) :
  reset_ram_base <= bv_unsigned pc < reset_ram_limit ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  range_contains reset_ram_base 0x80000000 pc W2 = true.
Proof.
  intros Hbounds Hrem.
  unfold range_contains.
  apply bool_decide_eq_true_2.
  split; [lia|].
  assert (Hmod : bv_unsigned pc mod 4 = 2).
  { rewrite <- Z.rem_mod_nonneg; [exact Hrem| |lia].
    apply bv_unsigned_in_range. }
  pose proof (Z.div_mod (bv_unsigned pc) 4 ltac:(lia)) as Hdecomp.
  rewrite Hmod in Hdecomp.
  unfold reset_ram_base, reset_ram_limit in *.
  change (bv_unsigned pc + 2 <= 0x100000000).
  lia.
Qed.

Theorem scalar_exact_board_reset_rvc_fetch_domain (pc : paddr) :
  reset_ram_base <= bv_unsigned pc < reset_ram_limit ->
  (Z.rem (bv_unsigned pc) 4 = 0 ->
    range_contains reset_ram_base 0x80000000 pc W4 = true /\
    pmp_check (csr_pmp (hart_csr scalar_board_reset_hart)) PrivM pc W4 AccFetch = true) /\
  (Z.rem (bv_unsigned pc) 4 = 2 ->
    range_contains reset_ram_base 0x80000000 pc W2 = true /\
    pmp_check (csr_pmp (hart_csr scalar_board_reset_hart)) PrivM pc W2 AccFetch = true).
Proof.
  intro Hbounds. split; intro Hrem.
  - split; [now apply scalar_reset_rvc_aligned_pc_in_ram|].
    apply scalar_reset_machine_pmp_fetch_any_width.
  - split; [now apply scalar_reset_rvc_residue_two_pc_in_ram|].
    apply scalar_reset_machine_pmp_fetch_any_width.
Qed.

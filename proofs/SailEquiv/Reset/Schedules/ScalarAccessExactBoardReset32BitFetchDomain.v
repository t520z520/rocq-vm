(** A four-byte RAM bound supplies the fetch ranges and reset PMP checks
    for both aligned and split fetches. *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart CSR PMP.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardInitialBare ScalarAccessExactBoardResetRvcFetchDomain.

Open Scope Z_scope.

Local Definition reset32_ram_base : Z := 0x80000000.
Local Definition reset32_ram_limit : Z := 0x100000000.

Lemma scalar_reset32_add4_unsigned (pc : paddr) :
  bv_unsigned pc + 4 < bv_modulus 64 ->
  bv_unsigned (bv_add_Z pc 4) = bv_unsigned pc + 4.
Proof.
  intro Hlt. rewrite bv_add_Z_unsigned. unfold bv_wrap.
  rewrite Z.mod_small; [reflexivity|].
  pose proof (bv_unsigned_in_range _ pc). lia.
Qed.

(** The byte bound alone proves every physical range needed by either the
    aligned W4 callback or the residue-two pair of W2 callbacks. *)
Theorem scalar_exact_board_reset_32bit_fetch_domain (pc : paddr) :
  reset32_ram_base <= bv_unsigned pc ->
  bv_unsigned pc + 4 <= reset32_ram_limit ->
  range_contains reset32_ram_base 0x80000000 pc W4 = true /\
  range_contains reset32_ram_base 0x80000000 pc W2 = true /\
  range_contains reset32_ram_base 0x80000000 (bv_add_Z pc 2) W2 = true /\
  pmp_check (csr_pmp (hart_csr scalar_board_reset_hart)) PrivM pc W4 AccFetch = true /\
  pmp_check (csr_pmp (hart_csr scalar_board_reset_hart)) PrivM pc W2 AccFetch = true /\
  pmp_check (csr_pmp (hart_csr scalar_board_reset_hart)) PrivM
    (bv_add_Z pc 2) W2 AccFetch = true.
Proof.
  intros Hbase Hbound.
  assert (Hplus2 : bv_unsigned (bv_add_Z pc 2) = bv_unsigned pc + 2).
  { rewrite bv_add_Z_unsigned. unfold bv_wrap.
    rewrite Z.mod_small; [reflexivity|].
    unfold reset32_ram_limit, bv_modulus in *.
    pose proof (bv_unsigned_in_range _ pc). lia. }
  repeat apply conj.
  - unfold range_contains. apply bool_decide_eq_true_2.
    change (reset32_ram_base <= bv_unsigned pc /\
      bv_unsigned pc + 4 <= reset32_ram_limit).
    exact (conj Hbase Hbound).
  - unfold range_contains. apply bool_decide_eq_true_2.
    change (reset32_ram_base <= bv_unsigned pc /\
      bv_unsigned pc + 2 <= reset32_ram_limit).
    lia.
  - unfold range_contains. apply bool_decide_eq_true_2.
    change (reset32_ram_base <= bv_unsigned (bv_add_Z pc 2) /\
      bv_unsigned (bv_add_Z pc 2) + 2 <= reset32_ram_limit).
    rewrite Hplus2. lia.
  - apply scalar_reset_machine_pmp_fetch_any_width.
  - apply scalar_reset_machine_pmp_fetch_any_width.
  - apply scalar_reset_machine_pmp_fetch_any_width.
Qed.

(** Adding four preserves either halfword residue, provided the address does
    not wrap. This is the recursion fact for mixed 2-byte/4-byte schedules. *)
Lemma scalar_reset32_add4_preserves_residue (pc : paddr) :
  bv_unsigned pc + 4 < bv_modulus 64 ->
  Z.rem (bv_unsigned (bv_add_Z pc 4)) 4 = Z.rem (bv_unsigned pc) 4.
Proof.
  intro Hlt.
  rewrite scalar_reset32_add4_unsigned by exact Hlt.
  pose proof (bv_unsigned_in_range _ pc) as Hunsigned.
  rewrite !Z.rem_mod_nonneg by lia.
  replace (bv_unsigned pc + 4) with (bv_unsigned pc + 1 * 4) by lia.
  apply Z.mod_add. lia.
Qed.

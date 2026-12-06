(** * Naturally aligned LR/SC accesses occupy a single page fragment *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast.
From RocqVMProofs.SailEquiv Require Import SailBridge ScalarAccessGeometry.

Open Scope Z_scope.

Theorem sail_aligned_atomic_virtual_geometry (va : vaddr) aw :
  let w := atomic_width_to_access aw in
  let bytes := width_bytes_Z w in
  is_aligned va w = true ->
  Sail.is_aligned_vaddr (ST.Virtaddr va) bytes = true /\
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr (ST.Virtaddr va)) bytes =
    ST.returnM (bytes, 0).
Proof.
  intros w bytes Halign. unfold is_aligned in Halign.
  apply bool_decide_eq_true_1 in Halign.
  change (bv_unsigned va mod bytes = 0) in Halign.
  assert (Hnonnegative : 0 <= bv_unsigned va) by apply bv_unsigned_in_range.
  assert (Hcount : bytes = 4 \/ bytes = 8) by (destruct aw; cbn [bytes w]; auto).
  split.
  - unfold Sail.is_aligned_vaddr.
    assert (Hu : @uint 64 va = bv_unsigned va).
    { unfold uint, MachineWord.MachineWord.word_to_N. cbn. now rewrite Z2N.id. }
    rewrite Hu, Z.rem_mod_nonneg by lia. now rewrite Halign.
  - cbn [Sail.bits_of_virtaddr].
    rewrite (sail_scalar_page_split va bytes) by lia.
    unfold scalar_first_page_bytes.
    pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)) as Hr.
    pose proof (Z.div_mod (bv_unsigned va) 4096 ltac:(lia)) as Hpage.
    pose proof (Z.div_mod (bv_unsigned va) bytes ltac:(lia)) as Hword.
    rewrite Halign in Hword.
    assert (Hfits : bv_unsigned va mod 4096 + bytes <= 4096).
    { destruct Hcount as [Hwidth | Hwidth]; rewrite Hwidth in *; lia. }
    rewrite Z.min_l by lia.
    now rewrite Z.sub_diag.
Qed.

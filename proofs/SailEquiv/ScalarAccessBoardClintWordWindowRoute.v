(** * Classify W4 fragments wholly inside the Sail CLINT aperture *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface CLINT.

Open Scope Z_scope.

Definition scalar_clint_word_register_offset (off : Z) : Prop :=
  off = 0 \/ off = 0x4000 \/ off = 0x4004 \/ off = 0xBFF8 \/ off = 0xBFFC.

Theorem scalar_clint_word_window_register_width off :
  0 <= off ->
  off + 4 <= 0xC0000 ->
  sail_clint_register_width 0xC0000 off W4 =
    (if bool_decide (scalar_clint_word_register_offset off) then Some W4 else None).
Proof.
  intros Hlow Hhigh.
  unfold sail_clint_register_width.
  rewrite bool_decide_true by (change (0 <= off /\ off + 4 <= 0xC0000); lia).
  unfold scalar_clint_word_register_offset.
  destruct (bool_decide (off = 0 \/ off = 0x4000 \/ off = 0x4004 \/ off = 0xBFF8 \/ off = 0xBFFC))
    eqn:Hoffset.
  - apply bool_decide_eq_true in Hoffset.
    destruct Hoffset as [-> | [-> | [-> | [-> | ->]]]]; reflexivity.
  - apply bool_decide_eq_false in Hoffset.
    destruct off as [|p|p].
    + exfalso. apply Hoffset. now left.
    + (* Follow the finite register decoder, leaving each wildcard intact. *)
      repeat match goal with
      | |- context [match ?bits with xI _ => _ | xO _ => _ | xH => _ end] =>
          is_var bits; destruct bits; cbn iota
      end;
        first [reflexivity | exfalso; apply Hoffset; auto 6].
    + reflexivity.
Qed.

Corollary scalar_clint_word_window_rejected_transactions pa st data kind :
  let off := bv_unsigned pa - 0x02000000 in
  0 <= off ->
  off + 4 <= 0xC0000 ->
  ~ scalar_clint_word_register_offset off ->
  sail_clint_transaction 0x02000000 0xC0000 (BusLoad pa W4 kind) st = (BusFault, st) /\
  sail_clint_transaction 0x02000000 0xC0000 (BusStore pa W4 data) st = (BusFault, st).
Proof.
  intros off Hlow Hhigh Hrejected.
  unfold sail_clint_transaction.
  change ((match sail_clint_register_width 0xC0000 off W4 with
    | Some width =>
        match clint_read_reg 1 st off width with
        | Some value => (BusOk value, st)
        | None => (BusFault, st)
        end
    | None => (BusFault, st)
    end) = (BusFault, st) /\
    (match sail_clint_register_width 0xC0000 off W4 with
    | Some width => (BusOk (Z_to_bv 64 0), clint_write_reg 1 st off width data)
    | None => (BusFault, st)
    end) = (BusFault, st)).
  rewrite scalar_clint_word_window_register_width by assumption.
  rewrite bool_decide_false by exact Hrejected.
  split; reflexivity.
Qed.

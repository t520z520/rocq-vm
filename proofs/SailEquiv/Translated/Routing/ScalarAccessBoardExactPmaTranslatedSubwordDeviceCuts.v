(** * Sub-doubleword page-split reads cannot reach a native CLINT or SIG register *)
From Stdlib Require Import List ZArith Lia Arith.PeanoNat.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_exact_board_subdoubleword_page_split_lengths va w len second :
  w <> W8 ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  (1 <= len < 4 /\ 1 <= snd second < 4)%nat.
Proof.
  intros Hword Hplan.
  destruct (scalar_paged_two_range_split va w len second Hplan) as (Hfirst & _ & Hsecond).
  rewrite Hsecond. cbn [snd]. unfold width_bytes_Z in Hfirst.
  clear - Hword Hfirst.
  destruct w; cbn [width_bytes] in *; try contradiction; lia.
Qed.

Lemma scalar_exact_board_short_clint_read_rejects_native pa len :
  (1 <= len < 4)%nat ->
  scalar_clint_window pa (Z.of_nat len) ->
  scalar_clint_native_register_rejected pa (scalar_uniform_width pa len).
Proof.
  intros Hsmall Hwindow.
  set (chunk := scalar_uniform_width pa len).
  pose proof (scalar_uniform_width_covers pa len) as Hcovers.
  change ((len / width_bytes chunk) * width_bytes chunk = len)%nat in Hcovers.
  assert (Hfits : (width_bytes chunk <= len)%nat).
  { destruct (Nat.le_gt_cases (width_bytes chunk) len) as [Hle | Hgt]; [exact Hle|].
    rewrite Nat.div_small in Hcovers by exact Hgt.
    clear - Hcovers Hsmall. cbn in Hcovers. lia. }
  assert (Hrange : scalar_clint_window pa (width_bytes_Z chunk)).
  { unfold scalar_clint_window in *. unfold width_bytes_Z. lia. }
  apply (proj2 (scalar_clint_window_native_register_rejection pa chunk Hrange)).
  destruct chunk; cbn [width_bytes] in Hfits.
  - exact I.
  - exact I.
  - exfalso. clear - Hfits Hsmall. lia.
  - exfalso. clear - Hfits Hsmall. lia.
Qed.

Theorem scalar_exact_board_subdoubleword_page_split_device_cuts va w len second :
  w <> W8 ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  snd second <> 4%nat /\
  (forall pa,
    scalar_clint_window pa (Z.of_nat len) ->
    scalar_clint_native_register_rejected pa (scalar_uniform_width pa len)) /\
  (forall pa,
    scalar_clint_window pa (Z.of_nat (snd second)) ->
    scalar_clint_native_register_rejected pa (scalar_uniform_width pa (snd second))).
Proof.
  intros Hword Hplan.
  destruct (scalar_exact_board_subdoubleword_page_split_lengths va w len second Hword Hplan)
    as [Hlow Hhigh].
  split; [lia|]. split; intros pa Hwindow;
    eapply scalar_exact_board_short_clint_read_rejects_native;
    [exact Hlow | exact Hwindow | exact Hhigh | exact Hwindow].
Qed.

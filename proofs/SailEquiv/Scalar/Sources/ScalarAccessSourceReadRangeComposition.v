(** * Append a successful source read range to a successful suffix *)

From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Sv39 Hart.

Import ListNotations.

Lemma scalar_read_ranges_success_cons
    translate cfg cs priv sbuf tlb first first_txns first_bytes tlb_mid
    rest rest_txns rest_bytes tlb_final :
  scalar_read_ranges translate cfg cs priv sbuf tlb [first] first_txns
    (LoadOk first_bytes tlb_mid) ->
  scalar_read_ranges translate cfg cs priv sbuf tlb_mid rest rest_txns
    (LoadOk rest_bytes tlb_final) ->
  scalar_read_ranges translate cfg cs priv sbuf tlb (first :: rest) (first_txns ++ rest_txns)
    (LoadOk (first_bytes ++ rest_bytes) tlb_final).
Proof.
  destruct first as [va len].
  intros Hfirst Hrest. inversion Hfirst; subst; try discriminate.
  match goal with
  | H : scalar_read_ranges _ _ _ _ _ _ [] _ _ |- _ => inversion H; subst; clear H
  end.
  match goal with H : LoadOk _ _ = LoadOk _ _ |- _ => inversion H; subst end.
  rewrite !app_nil_r, <- app_assoc.
  eapply ScalarReadRangesNext with (result := LoadOk rest_bytes tlb_final); eassumption.
Qed.

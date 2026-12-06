(** * Generated LR/SC decoding from raw source decoder output *)
From Stdlib Require Import ZArith.
From stdpp Require Import base decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessAtomicEncodingCoverage ScalarAccessLrEncoding ScalarAccessLrWordEncoding
  ScalarAccessScEncoding ScalarAccessScWordEncoding
  ScalarAccessLrSailDecode ScalarAccessLrWordSailDecode
  ScalarAccessScSailDecode ScalarAccessScWordSailDecode.

Open Scope Z_scope.

Theorem scalar_decoded_lr_sail_decode raw aw aq rl rd rs1 :
  bv_extract 0 7 raw = Z_to_bv 7 0x2F ->
  decode32 raw = Some (I_LR aw aq rl rd rs1) ->
  Sail.ext_decode raw = ST.returnM (ST.LOADRES
    (aq, rl, ST.Regidx rs1, width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd)).
Proof.
  intros Hop Hdecode.
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode.
  rewrite Hop in Hdecode.
  change (bv_unsigned (Z_to_bv 7 0x2F)) with 0x2F in Hdecode.
  cbn iota in Hdecode.
  remember (bv_unsigned (bv_extract 12 3 raw)) as width eqn:Hwidth.
  destruct width as [|[p|p|]|p]; try discriminate.
  all: destruct p; try discriminate.
  all: destruct (bool_decide (bv_unsigned (bv_extract 27 5 raw) = 2))
         eqn:Hfunct in Hdecode.
  all: try solve [destruct (bool_decide (bv_unsigned (bv_extract 27 5 raw) = 3))
    in Hdecode; [discriminate|destruct (decode_amo_op (bv_unsigned (bv_extract 27 5 raw)))
    in Hdecode; discriminate]].
  all: destruct (bool_decide (bv_unsigned (bv_extract 20 5 raw) = 0))
         eqn:Hrs2 in Hdecode; try discriminate.
  all: apply bool_decide_eq_true_1 in Hfunct, Hrs2.
  all: injection Hdecode as <- <- <- <- <-.
  all: first [rewrite <- (scalar_lr_d_encoding_coverage raw Hop
      ltac:(apply bv_eq; exact (eq_sym Hwidth)) ltac:(now apply bv_eq) ltac:(now apply bv_eq)) at 1;
      apply sail_decode_lr_d_symbolic
    | rewrite <- (scalar_lr_w_encoding_coverage raw Hop
      ltac:(apply bv_eq; exact (eq_sym Hwidth)) ltac:(now apply bv_eq) ltac:(now apply bv_eq)) at 1;
      apply sail_decode_lr_w_symbolic].
Qed.

Theorem scalar_decoded_sc_sail_decode raw aw aq rl rd rs1 rs2 :
  bv_extract 0 7 raw = Z_to_bv 7 0x2F ->
  decode32 raw = Some (I_SC aw aq rl rd rs1 rs2) ->
  Sail.ext_decode raw = ST.returnM (ST.STORECON
    (aq, rl, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd)).
Proof.
  intros Hop Hdecode.
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode.
  rewrite Hop in Hdecode.
  change (bv_unsigned (Z_to_bv 7 0x2F)) with 0x2F in Hdecode.
  cbn iota in Hdecode.
  remember (bv_unsigned (bv_extract 12 3 raw)) as width eqn:Hwidth.
  destruct width as [|[p|p|]|p]; try discriminate.
  all: destruct p; try discriminate.
  all: destruct (bool_decide (bv_unsigned (bv_extract 27 5 raw) = 2))
         in Hdecode; [destruct (bool_decide (bv_unsigned (bv_extract 20 5 raw) = 0))
                       in Hdecode; discriminate|].
  all: destruct (bool_decide (bv_unsigned (bv_extract 27 5 raw) = 3))
         eqn:Hfunct in Hdecode.
  all: try solve [destruct (decode_amo_op (bv_unsigned (bv_extract 27 5 raw)))
    in Hdecode; discriminate].
  all: apply bool_decide_eq_true_1 in Hfunct.
  all: injection Hdecode as <- <- <- <- <- <-.
  all: first [rewrite <- (scalar_sc_d_encoding_coverage raw Hop
      ltac:(apply bv_eq; exact (eq_sym Hwidth)) ltac:(now apply bv_eq)) at 1;
      apply sail_decode_sc_d_symbolic
    | rewrite <- (scalar_sc_w_encoding_coverage raw Hop
      ltac:(apply bv_eq; exact (eq_sym Hwidth)) ltac:(now apply bv_eq)) at 1;
      apply sail_decode_sc_w_symbolic].
Qed.

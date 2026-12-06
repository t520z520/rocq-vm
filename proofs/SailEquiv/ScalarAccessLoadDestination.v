(** * Scalar load byte extension and related integer register update *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge SailScalarPhysicalBus
  ScalarAccessPmaRangeComposition.

Open Scope Z_scope.

Lemma sail_scalar_load_extension_agrees w signed (bytes : list byte) :
  length bytes = width_bytes w ->
  (w = W8 -> signed = true) ->
  Sail.extend_value (negb signed)
    (Z_to_bv (Z.to_N (8 * width_bytes_Z w)) (little_endian_to_bv 8 bytes)) =
  (if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes).
Proof.
  intros Hlen Hw.
  unfold Sail.extend_value, le_bytes_to_sext64, le_bytes_to_word64.
  pose proof (little_endian_to_bv_bound 8 bytes) as Hbound.
  change (@length (bv 8) bytes = width_bytes w) in Hlen. rewrite Hlen in Hbound.
  destruct w, signed; cbv [negb width_bytes width_bytes_Z] in *;
    try (exfalso; specialize (Hw eq_refl); discriminate Hw).
  all: try solve [apply bv_eq; unfold Sail.sign_extend', Operators_mwords.sign_extend,
    Operators_mwords.exts_vec, MachineWord.sign_extend; rewrite bv_sign_extend_unsigned;
    reflexivity].
  all: try solve [apply bv_eq; unfold Sail.zero_extend', Operators_mwords.zero_extend,
    Operators_mwords.extz_vec, MachineWord.zero_extend;
    rewrite bv_zero_extend_unsigned by (vm_compute; discriminate);
    rewrite !Z_to_bv_small;
    [reflexivity | ..];
    lazymatch type of Hbound with
    | 0 <= ?value < ?limit =>
      let bound := eval vm_compute in limit in change (0 <= value < bound) in Hbound
    end;
    lazymatch goal with
    | |- 0 <= ?value < ?limit =>
      let bound := eval vm_compute in limit in change (0 <= value < bound); lia
    end].
  unfold Sail.sign_extend', Operators_mwords.sign_extend, Operators_mwords.exts_vec,
    MachineWord.sign_extend. apply bv_sign_extend_idemp.
Qed.

Theorem sail_scalar_load_write_destination cfg h s mem w (signed : bool) (bytes : list byte) (rd : reg_id) :
  let value := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
  let payload := Z_to_bv (Z.to_N (8 * width_bytes_Z w)) (little_endian_to_bv 8 bytes) in
  length bytes = width_bytes w ->
  (w = W8 -> signed = true) ->
  R_xregs h s ->
  exists trace,
    sail_run (sail_scalar_physical_effects cfg)
      (Sail.wX_bits (ST.Regidx rd) (Sail.extend_value (negb signed) payload))
      (s, mem) tt (sail_xwrite s rd value, mem) trace /\
    R_xregs (write_xreg h rd value) (sail_xwrite s rd value).
Proof.
  intros value payload Hlen Hw Hx.
  unfold payload. rewrite (sail_scalar_load_extension_agrees w signed bytes Hlen Hw).
  fold value.
  destruct (sail_wX_bits_runs reject_effects s rd value) as [trace Hrun].
  exists trace. split.
  - now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - now apply R_xregs_write.
Qed.

(** High mideleg source bits are absent from CSR immediate operands. *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import IrqEquivSelect ScalarAccessCauseModify ScalarAccessMidelegWrite ScalarAccessMidelegModify.

Open Scope Z_scope.

Lemma mideleg_csrrwi_immediate_overflow_bit_clear (operand : bv 5) :
  bv_bit (zext64 operand) 13 = false.
Proof.
  unfold bv_bit, zext64.
  rewrite bv_zero_extend_unsigned by lia.
  pose proof (bv_unsigned_in_range 5 operand) as Hrange.
  change (0 <= bv_unsigned operand < 32) in Hrange.
  assert (Hwide : 0 <= bv_unsigned operand < 2 ^ 13)
    by (change (0 <= bv_unsigned operand < 8192); lia).
  rewrite <- (Z.mod_small (bv_unsigned operand) (2 ^ 13) Hwide).
  apply Z.mod_pow2_bits_high. lia.
Qed.

Theorem scalar_mideleg_immediate_operand_overflow_bit_clear h (operand : bv 5) :
  bv_bit (scalar_mideleg_operand h true operand) 13 = false.
Proof.
  unfold scalar_mideleg_operand. apply mideleg_csrrwi_immediate_overflow_bit_clear.
Qed.

Theorem scalar_mideleg_csrrw_source_overflow_guard h immediate (operand : bv 5) :
  (immediate = true \/ bv_bit (read_xreg h operand) 13 = false) ->
  bv_bit (scalar_mideleg_operand h immediate operand) 13 = false.
Proof.
  intros [Himmediate | Hregister].
  - subst immediate. unfold scalar_mideleg_operand.
    apply mideleg_csrrwi_immediate_overflow_bit_clear.
  - destruct immediate; unfold scalar_mideleg_operand.
    + apply mideleg_csrrwi_immediate_overflow_bit_clear.
    + now rewrite Hregister.
Qed.

Lemma mideleg_modify_overflow_bit old source clear :
  bv_bit (scalar_cause_modify_value old source clear) 13 =
    if clear then (bv_bit old 13 && negb (bv_bit source 13))%bool
    else (bv_bit old 13 || bv_bit source 13)%bool.
Proof.
  unfold scalar_cause_modify_value.
  destruct clear.
  - rewrite bv_bit_and_64, bv_bit_not_64 by lia. reflexivity.
  - rewrite bv_bit_or_64 by lia. reflexivity.
Qed.

Theorem scalar_mideleg_immediate_modify_guard h (operand : bv 5) clear :
  bv_bit (csr_mideleg (hart_csr h)) 13 = false ->
  scalar_mideleg_modify_guard h operand true clear.
Proof.
  intros Hold _.
  unfold scalar_mideleg_modify_value, scalar_mideleg_operand.
  rewrite mideleg_modify_overflow_bit, Hold, mideleg_csrrwi_immediate_overflow_bit_clear.
  now destruct clear.
Qed.

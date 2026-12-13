(** * A read slice of a packed RAM range is the packed subrange *)
From Stdlib Require Import List ZArith Lia Ring.
From stdpp Require Import base bitvector.definitions list_numbers.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVMProofs.SailEquiv Require Import Bitfield RamChunks.

Import ListNotations.
Open Scope Z_scope.

Lemma little_endian_bytes_append (prefix suffix : list byte) :
  little_endian_to_bv 8 (prefix ++ suffix) =
    little_endian_to_bv 8 prefix +
    little_endian_to_bv 8 suffix * 2 ^ (8 * Z.of_nat (length prefix)).
Proof.
  induction prefix as [|b prefix IH].
  - change (little_endian_to_bv 8 suffix = 0 + little_endian_to_bv 8 suffix * 1). ring.
  - change (Z.lor (bv_unsigned b) (Z.shiftl (little_endian_to_bv 8 (prefix ++ suffix)) 8) =
      Z.lor (bv_unsigned b) (Z.shiftl (little_endian_to_bv 8 prefix) 8) +
      little_endian_to_bv 8 suffix * 2 ^ (8 * Z.of_nat (S (length prefix)))).
    rewrite !(Z.lor_comm (bv_unsigned b)), !(lor_shift_add 8), IH, Nat2Z.inj_succ.
    change (Z.of_N 8) with 8.
    replace (8 * Z.succ (Z.of_nat (length prefix)))
      with (8 * Z.of_nat (length prefix) + 8) by lia.
    rewrite Z.pow_add_r by lia. ring.
Qed.

Lemma scalar_read_extract_byte_slice (prefix bytes suffix : list byte) :
  let lo := (8 * N.of_nat (length prefix))%N in
  let width := (8 * N.of_nat (length bytes))%N in
  let total := (8 * N.of_nat (length (prefix ++ bytes ++ suffix)))%N in
  bv_extract lo width (Z_to_bv total (little_endian_to_bv 8 (prefix ++ bytes ++ suffix))) =
  Z_to_bv width (little_endian_to_bv 8 bytes).
Proof.
  intros lo width total.
  assert (Hprefix := little_endian_to_bv_bound 8 prefix).
  assert (Hbytes := little_endian_to_bv_bound 8 bytes).
  assert (Hall := little_endian_to_bv_bound 8 (prefix ++ bytes ++ suffix)).
  assert (Htotal : bv_modulus total = 2 ^ (Z.of_nat (length (prefix ++ bytes ++ suffix)) * Z.of_N 8)).
  { unfold total, bv_modulus. rewrite N2Z.inj_mul, nat_N_Z. f_equal. ring. }
  assert (Hall' : 0 <= little_endian_to_bv 8 (prefix ++ bytes ++ suffix) < bv_modulus total)
    by (rewrite Htotal; exact Hall).
  assert (Hbytes' : 0 <= little_endian_to_bv 8 bytes < bv_modulus width).
  { unfold width, bv_modulus. rewrite N2Z.inj_mul, nat_N_Z. rewrite Z.mul_comm. exact Hbytes. }
  apply bv_eq. rewrite bv_extract_unsigned, (Z_to_bv_small _ _ Hall'), (Z_to_bv_small _ _ Hbytes').
  unfold bv_wrap, bv_modulus, lo, width.
  rewrite !N2Z.inj_mul, !nat_N_Z.
  change (Z.of_N 8) with 8 in *.
  rewrite Z.shiftr_div_pow2 by lia.
  rewrite !little_endian_bytes_append.
  set (low_base := 2 ^ (8 * Z.of_nat (length prefix))).
  set (byte_base := 2 ^ (8 * Z.of_nat (length bytes))).
  assert (Hlow : 0 < low_base) by (unfold low_base; apply Z.pow_pos_nonneg; lia).
  assert (Hbase : 0 < byte_base) by (unfold byte_base; apply Z.pow_pos_nonneg; lia).
  rewrite Z.div_add by lia.
  rewrite Z.div_small by (unfold low_base; rewrite Z.mul_comm; exact Hprefix).
  rewrite Z.add_0_l, Z.mod_add by lia.
  apply Z.mod_small. unfold byte_base. rewrite Z.mul_comm. exact Hbytes.
Qed.

Theorem scalar_ram_read_extract_subrange ram pa (prefix bytes suffix : nat) :
  bv_extract (8 * N.of_nat prefix)%N (8 * N.of_nat bytes)%N
    (Z_to_bv (8 * N.of_nat (prefix + bytes + suffix))%N
      (little_endian_to_bv 8 (mem_read_bytes ram pa (prefix + bytes + suffix)))) =
  Z_to_bv (8 * N.of_nat bytes)%N
    (little_endian_to_bv 8 (mem_read_bytes ram (advance pa prefix) bytes)).
Proof.
  rewrite <- Nat.add_assoc, !mem_read_bytes_append.
  pose proof (scalar_read_extract_byte_slice
    (mem_read_bytes ram pa prefix)
    (mem_read_bytes ram (advance pa prefix) bytes)
    (mem_read_bytes ram (advance (advance pa prefix) bytes) suffix)) as H.
  cbv zeta in H.
  rewrite !length_app, !length_mem_read_bytes in H.
  exact H.
Qed.

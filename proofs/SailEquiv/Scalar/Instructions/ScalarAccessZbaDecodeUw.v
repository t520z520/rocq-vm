(** * Symbolic instruction words for Zba word-unsigned operations *)
From Stdlib Require Import ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge
  BExtEquiv_Zba ScalarAccessZbaDecode ScalarAccessZbaDecodeAddUw.

Open Scope Z_scope.

Theorem sail_decode_zba_rtypeuw_nonzero shift rs1 rs2 rd :
  @neq_vec 2 shift zba_sh0 = true ->
  Sail.ext_decode (encode_zba_register true shift rs1 rs2 rd) =
    ST.returnM (ST.ZBA_RTYPEUW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, shift)).
Proof.
  intro Hshift.
  assert (Hfunct7 : zba_register_funct7 true shift = Z_to_bv 7 0x10).
  { change (Z_to_bv 7 (if Z.eqb (bv_unsigned shift) 0 then 0x04 else 0x10) =
      Z_to_bv 7 0x10).
    assert (Hnonzero : Z.eqb (bv_unsigned shift) 0 = false).
    { apply Z.eqb_neq. intro Hzero.
      assert (Hword : shift = zba_sh0) by (apply bv_eq; exact Hzero).
      subst shift. discriminate Hshift. }
    now rewrite Hnonzero. }
  scalar_zba_decode_prefix ltac:(try rewrite Hfunct7).
  scalar_zba_decode_result
    (ST.ZBA_RTYPEUW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, shift))
    ltac:(change (@neq_vec 2 shift ('b"00") = true) in Hshift; rewrite Hshift).
Qed.

Theorem sail_decode_zba_register_cases (uw : bool) shift op rs1 rs2 rd :
  (if uw then vm_brop_zba_rtypeuw shift op else vm_brop_zba_rtype shift op) ->
  Sail.ext_decode (encode_zba_register uw shift rs1 rs2 rd) =
  ST.returnM (if uw
    then ST.ZBA_RTYPEUW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, shift)
    else ST.ZBA_RTYPE (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, shift)).
Proof.
  destruct uw; intro Hkind.
  - destruct Hkind as [[Hs _] | [[Hs _] | [[Hs _] | [Hs _]]]]; subst shift.
    + apply sail_decode_zba_adduw.
    + now apply sail_decode_zba_rtypeuw_nonzero.
    + now apply sail_decode_zba_rtypeuw_nonzero.
    + now apply sail_decode_zba_rtypeuw_nonzero.
  - apply sail_decode_zba_rtype.
    now apply (zba_shift_nonzero_of_rtype shift op).
Qed.

Corollary zba_register_decoders_agree (uw : bool) shift op rs1 rs2 rd :
  (if uw then vm_brop_zba_rtypeuw shift op else vm_brop_zba_rtype shift op) ->
  let word := encode_zba_register uw shift rs1 rs2 rd in
  decode32 word = Some (I_Bitmanip op rd rs1 rs2) /\
  Sail.ext_decode word =
  ST.returnM (if uw
    then ST.ZBA_RTYPEUW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, shift)
    else ST.ZBA_RTYPE (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, shift)).
Proof.
  intro Hkind. split.
  - now apply vm_decode_zba_register.
  - now apply (sail_decode_zba_register_cases uw shift op).
Qed.

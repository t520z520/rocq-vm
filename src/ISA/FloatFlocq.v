From Stdlib Require Import ZArith PArith Bool.
From stdpp Require Import base numbers bitvector.definitions.
From Flocq Require Import Core.Zaux Core.Digits Core.Float_prop
                          IEEE754.BinarySingleNaN IEEE754.Binary IEEE754.Bits.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import FloatOps.

Open Scope Z_scope.

Arguments Binary.B754_zero {prec} {emax}.
Arguments Binary.B754_infinity {prec} {emax}.
Arguments Binary.B754_nan {prec} {emax}.
Arguments Binary.B754_finite {prec} {emax}.

(** * Complete, Axiom-Free Flocq IEEE-754 Instance of [FloatOps]

    Implements binary32 (F) and binary64 (D) arithmetic, FMA, sqrt,
    comparisons, float<->float conversions, and float<->int conversions
    with exact RISC-V canonical NaNs and exact 5-bit [fflags] (NV, DZ, OF,
    UF with after-rounding tininess, and NX). *)

Definition rm_to_flocq (rm : RoundingMode) : mode :=
  match rm with
  | RM_RNE => mode_NE
  | RM_RTZ => mode_ZR
  | RM_RDN => mode_DN
  | RM_RUP => mode_UP
  | RM_RMM => mode_NA
  end.

Definition combine_flags (nv dz of_ uf nx : bool) : fp_flags :=
  let f0 := if nx  then fflag_NX else fflag_NONE in
  let f1 := if uf  then bv_or f0 fflag_UF else f0 in
  let f2 := if of_ then bv_or f1 fflag_OF else f1 in
  let f3 := if dz  then bv_or f2 fflag_DZ else f2 in
  if nv then bv_or f3 fflag_NV else f3.

(** ** Canonical RISC-V Bit-Encoding Wrappers *)

Definition encode_b32 (f : binary32) : word32 :=
  match f with
  | B754_nan _ _ _ => canon_nan32
  | _ => Z_to_bv 32 (bits_of_b32 f)
  end.

Definition encode_b64 (f : binary64) : word64 :=
  match f with
  | B754_nan _ _ _ => canon_nan64
  | _ => Z_to_bv 64 (bits_of_b64 f)
  end.

Definition decode_b32 (w : word32) : binary32 := b32_of_bits (bv_unsigned w).
Definition decode_b64 (w : word64) : binary64 := b64_of_bits (bv_unsigned w).

(** ** Exact Dyadic Rational Helpers for Exact OF / UF / NX Detection *)

(** Signed dyadic value [(-1)^s * m * 2^e], represented as [(num, exp)] where
    value = [num * 2^exp]. *)
Definition dyadic_of_bf {prec emax : Z} (f : binary_float prec emax) : option (Z * Z) :=
  match f with
  | B754_zero _ => Some (0, 0)
  | B754_finite s m e _ => Some (if s then - Z.pos m else Z.pos m, e)
  | _ => None
  end.

Definition dyadic_eq (a b : Z * Z) : bool :=
  let '(m1, e1) := a in
  let '(m2, e2) := b in
  if Z.leb e1 e2 then
    Z.eqb m1 (Z.shiftl m2 (e2 - e1))
  else
    Z.eqb (Z.shiftl m1 (e1 - e2)) m2.

Definition dyadic_add (a b : Z * Z) : Z * Z :=
  let '(m1, e1) := a in
  let '(m2, e2) := b in
  if Z.leb e1 e2 then (m1 + Z.shiftl m2 (e2 - e1), e1)
  else (Z.shiftl m1 (e1 - e2) + m2, e2).

Definition dyadic_sub (a b : Z * Z) : Z * Z :=
  let '(m1, e1) := a in
  let '(m2, e2) := b in
  dyadic_add (m1, e1) (- m2, e2).

Definition dyadic_mul (a b : Z * Z) : Z * Z :=
  let '(m1, e1) := a in
  let '(m2, e2) := b in
  (m1 * m2, e1 + e2).

(** Check whether [|m * 2^e| >= 2^emax] (exact overflow threshold check). *)
Definition dyadic_ge_pow2 (d : Z * Z) (k : Z) : bool :=
  let '(m, e) := d in
  let am := Z.abs m in
  if Z.eqb am 0 then false
  else if Z.leb k e then true
  else Z.leb (Z.shiftl 1 (k - e)) am.

(** Check whether a binary float is subnormal or zero (after-rounding tininess
    test for RISC-V UF flag: [|res| < 2^(3 - emax - 1) = 2^(2 - emax)]). *)
Definition bf_is_tiny {prec emax : Z} (f : binary_float prec emax) : bool :=
  match f with
  | B754_zero _ => true
  | B754_finite _ m e _ =>
      let emin := 3 - emax - prec in
      Z.eqb e emin && Z.ltb (Z.pos m) (Z.shiftl 1 (prec - 1))
  | _ => false
  end.

Definition bf_is_inf {prec emax : Z} (f : binary_float prec emax) : bool :=
  match f with B754_infinity _ => true | _ => false end.

Definition bf_is_finite {prec emax : Z} (f : binary_float prec emax) : bool :=
  match f with B754_zero _ | B754_finite _ _ _ _ => true | _ => false end.

(** Check whether rounding exact dyadic [d] to [(prec, emax)] overflows,
    including cases where RTZ/RDN/RUP clamp to max finite rather than Inf. *)
Definition dyadic_overflows (prec emax : Z) (m : mode) (d : Z * Z) : bool :=
  let '(num, exp) := d in
  if Z.eqb num 0 then false
  else
    let s := Z.ltb num 0 in
    let am := Z.pos (Z.to_pos (Z.abs num)) in
    (* Overflow iff unbounded rounding reaches magnitude >= 2^emax.
       Check against [2^emax - 2^(emax - prec - 1)] for nearest modes,
       and [2^emax] for directed/zero modes. *)
    if dyadic_ge_pow2 d emax then true
    else
      match m with
      | mode_NE | mode_NA =>
          (* Threshold: (2^(prec+1) - 1) * 2^(emax - prec - 1) *)
          let thr_m := Z.shiftl 1 (prec + 1) - 1 in
          let thr_e := emax - prec - 1 in
          let '(a_m, a_e) := (Z.abs num, exp) in
          if Z.leb a_e thr_e then
            Z.leb (Z.shiftl thr_m (thr_e - a_e)) a_m
          else
            Z.leb thr_m (Z.shiftl a_m (a_e - thr_e))
      | mode_UP =>
          (* Positive values > max_finite = (2^prec - 1) * 2^(emax - prec) *)
          if negb s then
            let max_m := Z.shiftl 1 prec - 1 in
            let max_e := emax - prec in
            let '(a_m, a_e) := (Z.abs num, exp) in
            if Z.leb a_e max_e then Z.ltb (Z.shiftl max_m (max_e - a_e)) a_m
            else Z.ltb max_m (Z.shiftl a_m (a_e - max_e))
          else false
      | mode_DN =>
          if s then
            let max_m := Z.shiftl 1 prec - 1 in
            let max_e := emax - prec in
            let '(a_m, a_e) := (Z.abs num, exp) in
            if Z.leb a_e max_e then Z.ltb (Z.shiftl max_m (max_e - a_e)) a_m
            else Z.ltb max_m (Z.shiftl a_m (a_e - max_e))
          else false
      | mode_ZR => false
      end.

Definition flags_from_exact_dyadic
    {prec emax : Z} (m : mode) (exact : Z * Z) (res : binary_float prec emax) : fp_flags :=
  let of_ := bf_is_inf res || dyadic_overflows prec emax m exact in
  let nx :=
    of_ ||
    match dyadic_of_bf res with
    | Some rd => negb (dyadic_eq exact rd)
    | None => true
    end
  in
  let uf := nx && negb (dyadic_overflows prec (2 - emax) m exact) in
  combine_flags false false of_ uf nx.

(** ** Binary32 Operations *)

Definition flocq_f32_add (rm : RoundingMode) (a b : word32) : fp_flags * word32 :=
  let m := rm_to_flocq rm in
  let fa := decode_b32 a in
  let fb := decode_b32 b in
  let res := b32_plus m fa fb in
  let flags :=
    if f32_is_snan a || f32_is_snan b then fflag_NV
    else if f32_is_nan a || f32_is_nan b then fflag_NONE
    else if f32_is_inf a && f32_is_inf b then
      if xorb (f32_sign a) (f32_sign b) then fflag_NV else fflag_NONE
    else if f32_is_inf a || f32_is_inf b then fflag_NONE
    else
      match dyadic_of_bf fa, dyadic_of_bf fb with
      | Some da, Some db => flags_from_exact_dyadic m (dyadic_add da db) res
      | _, _ => fflag_NONE
      end
  in
  (flags, encode_b32 res).

Definition flocq_f32_sub (rm : RoundingMode) (a b : word32) : fp_flags * word32 :=
  let m := rm_to_flocq rm in
  let fa := decode_b32 a in
  let fb := decode_b32 b in
  let res := b32_minus m fa fb in
  let flags :=
    if f32_is_snan a || f32_is_snan b then fflag_NV
    else if f32_is_nan a || f32_is_nan b then fflag_NONE
    else if f32_is_inf a && f32_is_inf b then
      if Bool.eqb (f32_sign a) (f32_sign b) then fflag_NV else fflag_NONE
    else if f32_is_inf a || f32_is_inf b then fflag_NONE
    else
      match dyadic_of_bf fa, dyadic_of_bf fb with
      | Some da, Some db => flags_from_exact_dyadic m (dyadic_sub da db) res
      | _, _ => fflag_NONE
      end
  in
  (flags, encode_b32 res).

Definition flocq_f32_mul (rm : RoundingMode) (a b : word32) : fp_flags * word32 :=
  let m := rm_to_flocq rm in
  let fa := decode_b32 a in
  let fb := decode_b32 b in
  let res := b32_mult m fa fb in
  let flags :=
    if f32_is_snan a || f32_is_snan b then fflag_NV
    else if f32_is_nan a || f32_is_nan b then fflag_NONE
    else if (f32_is_inf a && f32_is_zero b) || (f32_is_zero a && f32_is_inf b) then fflag_NV
    else if f32_is_inf a || f32_is_inf b then fflag_NONE
    else
      match dyadic_of_bf fa, dyadic_of_bf fb with
      | Some da, Some db => flags_from_exact_dyadic m (dyadic_mul da db) res
      | _, _ => fflag_NONE
      end
  in
  (flags, encode_b32 res).

Definition flocq_f32_muladd (rm : RoundingMode) (a b c : word32) : fp_flags * word32 :=
  let m := rm_to_flocq rm in
  let fa := decode_b32 a in
  let fb := decode_b32 b in
  let fc := decode_b32 c in
  let res := b32_fma m fa fb fc in
  let prod_invalid := (f32_is_inf a && f32_is_zero b) || (f32_is_zero a && f32_is_inf b) in
  let prod_inf := (f32_is_inf a && negb (f32_is_zero b) && negb (f32_is_nan b)) ||
                  (f32_is_inf b && negb (f32_is_zero a) && negb (f32_is_nan a)) in
  let prod_sign := xorb (f32_sign a) (f32_sign b) in
  let flags :=
    if f32_is_snan a || f32_is_snan b || f32_is_snan c || prod_invalid then fflag_NV
    else if f32_is_nan a || f32_is_nan b || f32_is_nan c then fflag_NONE
    else if prod_inf && f32_is_inf c then
      if xorb prod_sign (f32_sign c) then fflag_NV else fflag_NONE
    else if prod_inf || f32_is_inf c then fflag_NONE
    else
      match dyadic_of_bf fa, dyadic_of_bf fb, dyadic_of_bf fc with
      | Some da, Some db, Some dc =>
          flags_from_exact_dyadic m (dyadic_add (dyadic_mul da db) dc) res
      | _, _, _ => fflag_NONE
      end
  in
  (flags, encode_b32 res).

Definition div_exact_check {prec emax : Z}
    (da db : Z * Z) (res : binary_float prec emax) : bool :=
  match dyadic_of_bf res with
  | Some dr => dyadic_eq (dyadic_mul dr db) da
  | None => false
  end.

(** Exact overflow check for division [a / b] when [res] is finite max or Inf. *)
Definition div_overflows {prec emax : Z} (m : mode) (da db : Z * Z) (res : binary_float prec emax) : bool :=
  if bf_is_inf res then true
  else
    let '(ma, ea) := da in
    let '(mb, eb) := db in
    let s := xorb (Z.ltb ma 0) (Z.ltb mb 0) in
    let ama := Z.abs ma in
    let amb := Z.abs mb in
    (* Check |a/b| >= 2^emax, i.e., |a| >= |b| * 2^emax *)
    let ge_emax :=
      let e_rhs := eb + emax in
      if Z.leb ea e_rhs then Z.leb (Z.shiftl amb (e_rhs - ea)) ama
      else Z.leb amb (Z.shiftl ama (ea - e_rhs))
    in
    if ge_emax then true
    else
      match m with
      | mode_UP =>
          if negb s then
            let max_m := Z.shiftl 1 prec - 1 in
            let max_e := emax - prec in
            let rhs := (amb * max_m, eb + max_e) in
            let '(rm', re') := rhs in
            if Z.leb ea re' then Z.ltb (Z.shiftl rm' (re' - ea)) ama
            else Z.ltb rm' (Z.shiftl ama (ea - re'))
          else false
      | mode_DN =>
          if s then
            let max_m := Z.shiftl 1 prec - 1 in
            let max_e := emax - prec in
            let rhs := (amb * max_m, eb + max_e) in
            let '(rm', re') := rhs in
            if Z.leb ea re' then Z.ltb (Z.shiftl rm' (re' - ea)) ama
            else Z.ltb rm' (Z.shiftl ama (ea - re'))
          else false
      | _ => false
      end.

Definition flocq_f32_div (rm : RoundingMode) (a b : word32) : fp_flags * word32 :=
  let m := rm_to_flocq rm in
  let fa := decode_b32 a in
  let fb := decode_b32 b in
  let res := b32_div m fa fb in
  let flags :=
    if f32_is_snan a || f32_is_snan b then fflag_NV
    else if f32_is_nan a || f32_is_nan b then fflag_NONE
    else if (f32_is_zero a && f32_is_zero b) || (f32_is_inf a && f32_is_inf b) then fflag_NV
    else if f32_is_zero b && negb (f32_is_inf a) then fflag_DZ
    else if f32_is_inf a || f32_is_inf b || f32_is_zero a then fflag_NONE
    else
      match dyadic_of_bf fa, dyadic_of_bf fb with
      | Some da, Some db =>
          let of_ := div_overflows m da db res in
          let nx  := of_ || negb (div_exact_check da db res) in
          let uf  := nx && bf_is_tiny res in
          combine_flags false false of_ uf nx
      | _, _ => fflag_NONE
      end
  in
  (flags, encode_b32 res).

Definition sqrt_exact_check {prec emax : Z}
    (da : Z * Z) (res : binary_float prec emax) : bool :=
  match dyadic_of_bf res with
  | Some dr => dyadic_eq (dyadic_mul dr dr) da
  | None => false
  end.

Definition flocq_f32_sqrt (rm : RoundingMode) (a : word32) : fp_flags * word32 :=
  let m := rm_to_flocq rm in
  let fa := decode_b32 a in
  let res := b32_sqrt m fa in
  let flags :=
    if f32_is_snan a then fflag_NV
    else if f32_is_nan a then fflag_NONE
    else if f32_is_zero a then fflag_NONE
    else if f32_sign a then fflag_NV
    else if f32_is_inf a then fflag_NONE
    else
      match dyadic_of_bf fa with
      | Some da =>
          let nx := negb (sqrt_exact_check da res) in
          combine_flags false false false false nx
      | None => fflag_NONE
      end
  in
  (flags, encode_b32 res).

(** ** Binary64 Operations *)

Definition flocq_f64_add (rm : RoundingMode) (a b : word64) : fp_flags * word64 :=
  let m := rm_to_flocq rm in
  let fa := decode_b64 a in
  let fb := decode_b64 b in
  let res := b64_plus m fa fb in
  let flags :=
    if f64_is_snan a || f64_is_snan b then fflag_NV
    else if f64_is_nan a || f64_is_nan b then fflag_NONE
    else if f64_is_inf a && f64_is_inf b then
      if xorb (f64_sign a) (f64_sign b) then fflag_NV else fflag_NONE
    else if f64_is_inf a || f64_is_inf b then fflag_NONE
    else
      match dyadic_of_bf fa, dyadic_of_bf fb with
      | Some da, Some db => flags_from_exact_dyadic m (dyadic_add da db) res
      | _, _ => fflag_NONE
      end
  in
  (flags, encode_b64 res).

Definition flocq_f64_sub (rm : RoundingMode) (a b : word64) : fp_flags * word64 :=
  let m := rm_to_flocq rm in
  let fa := decode_b64 a in
  let fb := decode_b64 b in
  let res := b64_minus m fa fb in
  let flags :=
    if f64_is_snan a || f64_is_snan b then fflag_NV
    else if f64_is_nan a || f64_is_nan b then fflag_NONE
    else if f64_is_inf a && f64_is_inf b then
      if Bool.eqb (f64_sign a) (f64_sign b) then fflag_NV else fflag_NONE
    else if f64_is_inf a || f64_is_inf b then fflag_NONE
    else
      match dyadic_of_bf fa, dyadic_of_bf fb with
      | Some da, Some db => flags_from_exact_dyadic m (dyadic_sub da db) res
      | _, _ => fflag_NONE
      end
  in
  (flags, encode_b64 res).

Definition flocq_f64_mul (rm : RoundingMode) (a b : word64) : fp_flags * word64 :=
  let m := rm_to_flocq rm in
  let fa := decode_b64 a in
  let fb := decode_b64 b in
  let res := b64_mult m fa fb in
  let flags :=
    if f64_is_snan a || f64_is_snan b then fflag_NV
    else if f64_is_nan a || f64_is_nan b then fflag_NONE
    else if (f64_is_inf a && f64_is_zero b) || (f64_is_zero a && f64_is_inf b) then fflag_NV
    else if f64_is_inf a || f64_is_inf b then fflag_NONE
    else
      match dyadic_of_bf fa, dyadic_of_bf fb with
      | Some da, Some db => flags_from_exact_dyadic m (dyadic_mul da db) res
      | _, _ => fflag_NONE
      end
  in
  (flags, encode_b64 res).

Definition flocq_f64_muladd (rm : RoundingMode) (a b c : word64) : fp_flags * word64 :=
  let m := rm_to_flocq rm in
  let fa := decode_b64 a in
  let fb := decode_b64 b in
  let fc := decode_b64 c in
  let res := b64_fma m fa fb fc in
  let prod_invalid := (f64_is_inf a && f64_is_zero b) || (f64_is_zero a && f64_is_inf b) in
  let prod_inf := (f64_is_inf a && negb (f64_is_zero b) && negb (f64_is_nan b)) ||
                  (f64_is_inf b && negb (f64_is_zero a) && negb (f64_is_nan a)) in
  let prod_sign := xorb (f64_sign a) (f64_sign b) in
  let flags :=
    if f64_is_snan a || f64_is_snan b || f64_is_snan c || prod_invalid then fflag_NV
    else if f64_is_nan a || f64_is_nan b || f64_is_nan c then fflag_NONE
    else if prod_inf && f64_is_inf c then
      if xorb prod_sign (f64_sign c) then fflag_NV else fflag_NONE
    else if prod_inf || f64_is_inf c then fflag_NONE
    else
      match dyadic_of_bf fa, dyadic_of_bf fb, dyadic_of_bf fc with
      | Some da, Some db, Some dc =>
          flags_from_exact_dyadic m (dyadic_add (dyadic_mul da db) dc) res
      | _, _, _ => fflag_NONE
      end
  in
  (flags, encode_b64 res).

Definition flocq_f64_div (rm : RoundingMode) (a b : word64) : fp_flags * word64 :=
  let m := rm_to_flocq rm in
  let fa := decode_b64 a in
  let fb := decode_b64 b in
  let res := b64_div m fa fb in
  let flags :=
    if f64_is_snan a || f64_is_snan b then fflag_NV
    else if f64_is_nan a || f64_is_nan b then fflag_NONE
    else if (f64_is_zero a && f64_is_zero b) || (f64_is_inf a && f64_is_inf b) then fflag_NV
    else if f64_is_zero b && negb (f64_is_inf a) then fflag_DZ
    else if f64_is_inf a || f64_is_inf b || f64_is_zero a then fflag_NONE
    else
      match dyadic_of_bf fa, dyadic_of_bf fb with
      | Some da, Some db =>
          let of_ := div_overflows m da db res in
          let nx  := of_ || negb (div_exact_check da db res) in
          let uf  := nx && bf_is_tiny res in
          combine_flags false false of_ uf nx
      | _, _ => fflag_NONE
      end
  in
  (flags, encode_b64 res).

Definition flocq_f64_sqrt (rm : RoundingMode) (a : word64) : fp_flags * word64 :=
  let m := rm_to_flocq rm in
  let fa := decode_b64 a in
  let res := b64_sqrt m fa in
  let flags :=
    if f64_is_snan a then fflag_NV
    else if f64_is_nan a then fflag_NONE
    else if f64_is_zero a then fflag_NONE
    else if f64_sign a then fflag_NV
    else if f64_is_inf a then fflag_NONE
    else
      match dyadic_of_bf fa with
      | Some da =>
          let nx := negb (sqrt_exact_check da res) in
          combine_flags false false false false nx
      | None => fflag_NONE
      end
  in
  (flags, encode_b64 res).

(** ** Comparisons *)

Definition flocq_f32_eq (a b : word32) : fp_flags * bool :=
  let nv := if f32_is_snan a || f32_is_snan b then fflag_NV else fflag_NONE in
  let res := match b32_compare (decode_b32 a) (decode_b32 b) with Some Eq => true | _ => false end in
  (nv, res).

Definition flocq_f32_lt (a b : word32) : fp_flags * bool :=
  let nv := if f32_is_nan a || f32_is_nan b then fflag_NV else fflag_NONE in
  let res := match b32_compare (decode_b32 a) (decode_b32 b) with Some Lt => true | _ => false end in
  (nv, res).

Definition flocq_f32_le (a b : word32) : fp_flags * bool :=
  let nv := if f32_is_nan a || f32_is_nan b then fflag_NV else fflag_NONE in
  let res := match b32_compare (decode_b32 a) (decode_b32 b) with Some Lt | Some Eq => true | _ => false end in
  (nv, res).

Definition flocq_f32_lt_quiet (a b : word32) : fp_flags * bool :=
  let nv := if f32_is_snan a || f32_is_snan b then fflag_NV else fflag_NONE in
  let res := match b32_compare (decode_b32 a) (decode_b32 b) with Some Lt => true | _ => false end in
  (nv, res).

Definition flocq_f64_eq (a b : word64) : fp_flags * bool :=
  let nv := if f64_is_snan a || f64_is_snan b then fflag_NV else fflag_NONE in
  let res := match b64_compare (decode_b64 a) (decode_b64 b) with Some Eq => true | _ => false end in
  (nv, res).

Definition flocq_f64_lt (a b : word64) : fp_flags * bool :=
  let nv := if f64_is_nan a || f64_is_nan b then fflag_NV else fflag_NONE in
  let res := match b64_compare (decode_b64 a) (decode_b64 b) with Some Lt => true | _ => false end in
  (nv, res).

Definition flocq_f64_le (a b : word64) : fp_flags * bool :=
  let nv := if f64_is_nan a || f64_is_nan b then fflag_NV else fflag_NONE in
  let res := match b64_compare (decode_b64 a) (decode_b64 b) with Some Lt | Some Eq => true | _ => false end in
  (nv, res).

Definition flocq_f64_lt_quiet (a b : word64) : fp_flags * bool :=
  let nv := if f64_is_snan a || f64_is_snan b then fflag_NV else fflag_NONE in
  let res := match b64_compare (decode_b64 a) (decode_b64 b) with Some Lt => true | _ => false end in
  (nv, res).

(** ** Float <-> Float and Integer <-> Float Conversions *)

Definition Hprec32 : (0 < 24)%Z := eq_refl.
Definition Hprec_emax32 : (24 < 128)%Z := eq_refl.
Definition Hprec64 : (0 < 53)%Z := eq_refl.
Definition Hprec_emax64 : (53 < 1024)%Z := eq_refl.

Definition b32_of_Z (rm : RoundingMode) (z : Z) : fp_flags * word32 :=
  let m := rm_to_flocq rm in
  let res : binary32 :=
    match z with
    | Z0 => B754_zero false
    | Zpos p => binary_normalize 24 128 Hprec32 Hprec_emax32 m (Zpos p) 0 false
    | Zneg p => binary_normalize 24 128 Hprec32 Hprec_emax32 m (Zneg p) 0 true
    end
  in
  (flags_from_exact_dyadic m (z, 0) res, encode_b32 res).

Definition b64_of_Z (rm : RoundingMode) (z : Z) : fp_flags * word64 :=
  let m := rm_to_flocq rm in
  let res : binary64 :=
    match z with
    | Z0 => B754_zero false
    | Zpos p => binary_normalize 53 1024 Hprec64 Hprec_emax64 m (Zpos p) 0 false
    | Zneg p => binary_normalize 53 1024 Hprec64 Hprec_emax64 m (Zneg p) 0 true
    end
  in
  (flags_from_exact_dyadic m (z, 0) res, encode_b64 res).

Definition flocq_f32_to_f64 (rm : RoundingMode) (a : word32) : fp_flags * word64 :=
  if f32_is_snan a then (fflag_NV, canon_nan64)
  else if f32_is_nan a then (fflag_NONE, canon_nan64)
  else
    let fa := decode_b32 a in
    let res : binary64 :=
      match fa with
      | B754_zero s => B754_zero s
      | B754_infinity s => B754_infinity s
      | B754_nan _ _ _ => proj1_sig default_nan_pl64
      | B754_finite s m e _ =>
          binary_normalize 53 1024 Hprec64 Hprec_emax64 (rm_to_flocq rm)
            (if s then Zneg m else Zpos m) e s
      end
    in
    (fflag_NONE, encode_b64 res).

Definition flocq_f64_to_f32 (rm : RoundingMode) (a : word64) : fp_flags * word32 :=
  let m := rm_to_flocq rm in
  if f64_is_snan a then (fflag_NV, canon_nan32)
  else if f64_is_nan a then (fflag_NONE, canon_nan32)
  else
    let fa := decode_b64 a in
    match fa with
    | B754_zero s => (fflag_NONE, encode_b32 (@B754_zero 24 128 s))
    | B754_infinity s => (fflag_NONE, encode_b32 (@B754_infinity 24 128 s))
    | B754_nan _ _ _ => (fflag_NONE, canon_nan32)
    | B754_finite s mant e _ =>
        let res :=
          binary_normalize 24 128 Hprec32 Hprec_emax32 m
            (if s then Zneg mant else Zpos mant) e s
        in
        let da := (if s then - Z.pos mant else Z.pos mant, e) in
        (flags_from_exact_dyadic m da res, encode_b32 res)
    end.

(** Exact rounding of a finite dyadic value [(-1)^s * m * 2^e] to an integer
    [(rounded_Z, inexact : bool)] under IEEE-754 rounding mode [rm]. *)
Definition round_dyadic_to_Z (rm : RoundingMode) (s : bool) (m : positive) (e : Z) : Z * bool :=
  let signed_m := if s then - Z.pos m else Z.pos m in
  if Z.leb 0 e then
    (Z.shiftl signed_m e, false)
  else
    let k := - e in
    let q := Z.shiftr (Z.pos m) k in
    let r := Z.land (Z.pos m) (Z.ones k) in
    let inexact := negb (Z.eqb r 0) in
    if negb inexact then
      (if s then - q else q, false)
    else
      let half := Z.shiftl 1 (k - 1) in
      let inc :=
        match rm with
        | RM_RTZ => false
        | RM_RDN => s
        | RM_RUP => negb s
        | RM_RMM => Z.leb half r
        | RM_RNE =>
            if Z.ltb half r then true
            else if Z.eqb half r then Z.odd q
            else false
        end
      in
      let mag := if inc then q + 1 else q in
      (if s then - mag else mag, true).

(** Convert any binary float to a clamped integer in [[min_v, max_v]] per RISC-V:
    - NaN or +Inf -> [max_v] with NV
    - -Inf        -> [min_v] with NV
    - Out-of-range after rounding -> clamp to [min_v]/[max_v] with NV (only NV, not NX)
    - In-range    -> rounded integer with NX iff fractional part was non-zero. *)
Definition bf_to_int_range
    {prec emax : Z} (min_v max_v : Z) (rm : RoundingMode)
    (f : binary_float prec emax) : fp_flags * Z :=
  match f with
  | B754_nan _ _ _ => (fflag_NV, max_v)
  | B754_infinity false => (fflag_NV, max_v)
  | B754_infinity true  => (fflag_NV, min_v)
  | B754_zero _ => (fflag_NONE, 0)
  | B754_finite s m e _ =>
      let '(z, inexact) := round_dyadic_to_Z rm s m e in
      if Z.ltb z min_v then (fflag_NV, min_v)
      else if Z.ltb max_v z then (fflag_NV, max_v)
      else (if inexact then fflag_NX else fflag_NONE, z)
  end.

Definition min_i32 : Z := - (2 ^ 31).
Definition max_i32 : Z := 2 ^ 31 - 1.
Definition max_u32 : Z := 2 ^ 32 - 1.
Definition min_i64 : Z := - (2 ^ 63).
Definition max_i64 : Z := 2 ^ 63 - 1.
Definition max_u64 : Z := 2 ^ 64 - 1.

Definition flocq_f32_to_i32 (rm : RoundingMode) (a : word32) : fp_flags * word32 :=
  let '(fl, z) := bf_to_int_range min_i32 max_i32 rm (decode_b32 a) in (fl, Z_to_bv 32 z).
Definition flocq_f32_to_u32 (rm : RoundingMode) (a : word32) : fp_flags * word32 :=
  let '(fl, z) := bf_to_int_range 0 max_u32 rm (decode_b32 a) in (fl, Z_to_bv 32 z).
Definition flocq_f32_to_i64 (rm : RoundingMode) (a : word32) : fp_flags * word64 :=
  let '(fl, z) := bf_to_int_range min_i64 max_i64 rm (decode_b32 a) in (fl, Z_to_bv 64 z).
Definition flocq_f32_to_u64 (rm : RoundingMode) (a : word32) : fp_flags * word64 :=
  let '(fl, z) := bf_to_int_range 0 max_u64 rm (decode_b32 a) in (fl, Z_to_bv 64 z).

Definition flocq_f64_to_i32 (rm : RoundingMode) (a : word64) : fp_flags * word32 :=
  let '(fl, z) := bf_to_int_range min_i32 max_i32 rm (decode_b64 a) in (fl, Z_to_bv 32 z).
Definition flocq_f64_to_u32 (rm : RoundingMode) (a : word64) : fp_flags * word32 :=
  let '(fl, z) := bf_to_int_range 0 max_u32 rm (decode_b64 a) in (fl, Z_to_bv 32 z).
Definition flocq_f64_to_i64 (rm : RoundingMode) (a : word64) : fp_flags * word64 :=
  let '(fl, z) := bf_to_int_range min_i64 max_i64 rm (decode_b64 a) in (fl, Z_to_bv 64 z).
Definition flocq_f64_to_u64 (rm : RoundingMode) (a : word64) : fp_flags * word64 :=
  let '(fl, z) := bf_to_int_range 0 max_u64 rm (decode_b64 a) in (fl, Z_to_bv 64 z).

Definition flocq_i32_to_f32 (rm : RoundingMode) (a : word32) : fp_flags * word32 :=
  b32_of_Z rm (bv_signed a).
Definition flocq_u32_to_f32 (rm : RoundingMode) (a : word32) : fp_flags * word32 :=
  b32_of_Z rm (bv_unsigned a).
Definition flocq_i64_to_f32 (rm : RoundingMode) (a : word64) : fp_flags * word32 :=
  b32_of_Z rm (bv_signed a).
Definition flocq_u64_to_f32 (rm : RoundingMode) (a : word64) : fp_flags * word32 :=
  b32_of_Z rm (bv_unsigned a).

Definition flocq_i32_to_f64 (rm : RoundingMode) (a : word32) : fp_flags * word64 :=
  b64_of_Z rm (bv_signed a).
Definition flocq_u32_to_f64 (rm : RoundingMode) (a : word32) : fp_flags * word64 :=
  b64_of_Z rm (bv_unsigned a).
Definition flocq_i64_to_f64 (rm : RoundingMode) (a : word64) : fp_flags * word64 :=
  b64_of_Z rm (bv_signed a).
Definition flocq_u64_to_f64 (rm : RoundingMode) (a : word64) : fp_flags * word64 :=
  b64_of_Z rm (bv_unsigned a).

(** ** Production Axiom-Free [FloatOps] Instance *)

Global Instance FlocqFloatOps : FloatOps := {|
  fp_f32_add      := flocq_f32_add;
  fp_f32_sub      := flocq_f32_sub;
  fp_f32_mul      := flocq_f32_mul;
  fp_f32_div      := flocq_f32_div;
  fp_f32_muladd   := flocq_f32_muladd;
  fp_f32_sqrt     := flocq_f32_sqrt;

  fp_f64_add      := flocq_f64_add;
  fp_f64_sub      := flocq_f64_sub;
  fp_f64_mul      := flocq_f64_mul;
  fp_f64_div      := flocq_f64_div;
  fp_f64_muladd   := flocq_f64_muladd;
  fp_f64_sqrt     := flocq_f64_sqrt;

  fp_f32_eq       := flocq_f32_eq;
  fp_f32_lt       := flocq_f32_lt;
  fp_f32_le       := flocq_f32_le;
  fp_f32_lt_quiet := flocq_f32_lt_quiet;

  fp_f64_eq       := flocq_f64_eq;
  fp_f64_lt       := flocq_f64_lt;
  fp_f64_le       := flocq_f64_le;
  fp_f64_lt_quiet := flocq_f64_lt_quiet;

  fp_f32_to_f64   := flocq_f32_to_f64;
  fp_f64_to_f32   := flocq_f64_to_f32;

  fp_f32_to_i32   := flocq_f32_to_i32;
  fp_f32_to_u32   := flocq_f32_to_u32;
  fp_f32_to_i64   := flocq_f32_to_i64;
  fp_f32_to_u64   := flocq_f32_to_u64;

  fp_f64_to_i32   := flocq_f64_to_i32;
  fp_f64_to_u32   := flocq_f64_to_u32;
  fp_f64_to_i64   := flocq_f64_to_i64;
  fp_f64_to_u64   := flocq_f64_to_u64;

  fp_i32_to_f32   := flocq_i32_to_f32;
  fp_u32_to_f32   := flocq_u32_to_f32;
  fp_i64_to_f32   := flocq_i64_to_f32;
  fp_u64_to_f32   := flocq_u64_to_f32;

  fp_i32_to_f64   := flocq_i32_to_f64;
  fp_u32_to_f64   := flocq_u32_to_f64;
  fp_i64_to_f64   := flocq_i64_to_f64;
  fp_u64_to_f64   := flocq_u64_to_f64;
|}.

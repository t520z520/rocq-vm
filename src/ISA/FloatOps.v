From Stdlib Require Import ZArith Bool.
From stdpp Require Import base numbers bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast.

Open Scope Z_scope.

(** * Parameterized IEEE-754 Floating-Point Kernel & RISC-V Envelope

    Raw IEEE-754 scalar arithmetic is factored into [Class FloatOps] so that:
    - Production semantics instantiates [FloatOps] with a complete, axiom-free
      Flocq implementation ([src/ISA/FloatFlocq.v]).
    - Golden-model equivalence proofs ([proofs/SailEquiv/]) can instantiate
      [FloatOps] with Sail's axiomatized [Riscv.riscv_f32*] / [riscv_f64*]
      kernels without introducing extra equating axioms.

    All RISC-V-specific envelope behavior (NaN-boxing, canonical NaNs,
    fclass, fsgnj, fmin/fmax tie-breaking, rounding mode resolution) is
    implemented directly in this module. *)

Definition fp_flags := bv 5.

Definition fflag_NX : fp_flags := Z_to_bv 5 0x01. (* Inexact *)
Definition fflag_UF : fp_flags := Z_to_bv 5 0x02. (* Underflow *)
Definition fflag_OF : fp_flags := Z_to_bv 5 0x04. (* Overflow *)
Definition fflag_DZ : fp_flags := Z_to_bv 5 0x08. (* Divide by Zero *)
Definition fflag_NV : fp_flags := Z_to_bv 5 0x10. (* Invalid Operation *)
Definition fflag_NONE : fp_flags := Z_to_bv 5 0x00.

(** Canonical quiet NaNs in RISC-V. *)
Definition canon_nan32 : word32 := Z_to_bv 32 0x7FC00000.
Definition canon_nan64 : word64 := Z_to_bv 64 0x7FF8000000000000.

(** ** NaN-Boxing for Single-Precision (F) Values in 64-Bit FPRs *)

Definition is_nan_boxed (v : word64) : bool :=
  bool_decide (bv_unsigned (bv_extract 32 32 v) = 0xFFFFFFFF).

Definition unbox_f32 (v : word64) : word32 :=
  if is_nan_boxed v then bv_extract 0 32 v else canon_nan32.

Definition box_f32 (v : word32) : word64 :=
  bv_concat 64 (Z_to_bv 32 0xFFFFFFFF) v.

(** ** Bit-Level Classification Helpers *)

Definition f32_sign (v : word32) : bool := bv_bit v 31.
Definition f32_exp  (v : word32) : Z    := bv_unsigned (bv_extract 23 8 v).
Definition f32_frac (v : word32) : Z    := bv_unsigned (bv_extract 0 23 v).

Definition f32_is_nan  (v : word32) : bool :=
  bool_decide (f32_exp v = 0xFF /\ f32_frac v <> 0).
Definition f32_is_snan (v : word32) : bool :=
  f32_is_nan v && negb (bv_bit v 22).
Definition f32_is_qnan (v : word32) : bool :=
  f32_is_nan v && bv_bit v 22.
Definition f32_is_inf  (v : word32) : bool :=
  bool_decide (f32_exp v = 0xFF /\ f32_frac v = 0).
Definition f32_is_zero (v : word32) : bool :=
  bool_decide (f32_exp v = 0 /\ f32_frac v = 0).
Definition f32_is_subnormal (v : word32) : bool :=
  bool_decide (f32_exp v = 0 /\ f32_frac v <> 0).

Definition f64_sign (v : word64) : bool := bv_bit v 63.
Definition f64_exp  (v : word64) : Z    := bv_unsigned (bv_extract 52 11 v).
Definition f64_frac (v : word64) : Z    := bv_unsigned (bv_extract 0 52 v).

Definition f64_is_nan  (v : word64) : bool :=
  bool_decide (f64_exp v = 0x7FF /\ f64_frac v <> 0).
Definition f64_is_snan (v : word64) : bool :=
  f64_is_nan v && negb (bv_bit v 51).
Definition f64_is_qnan (v : word64) : bool :=
  f64_is_nan v && bv_bit v 51.
Definition f64_is_inf  (v : word64) : bool :=
  bool_decide (f64_exp v = 0x7FF /\ f64_frac v = 0).
Definition f64_is_zero (v : word64) : bool :=
  bool_decide (f64_exp v = 0 /\ f64_frac v = 0).
Definition f64_is_subnormal (v : word64) : bool :=
  bool_decide (f64_exp v = 0 /\ f64_frac v <> 0).

(** ** FCLASS.S / FCLASS.D (10-bit one-hot mask) *)

Definition eval_fclass32 (v : word32) : word64 :=
  let s := f32_sign v in
  let bit :=
    if f32_is_snan v then 8
    else if f32_is_qnan v then 9
    else if f32_is_inf v then (if s then 0 else 7)
    else if f32_is_zero v then (if s then 3 else 4)
    else if f32_is_subnormal v then (if s then 2 else 5)
    else (if s then 1 else 6)
  in
  Z_to_bv 64 (Z.shiftl 1 bit).

Definition eval_fclass64 (v : word64) : word64 :=
  let s := f64_sign v in
  let bit :=
    if f64_is_snan v then 8
    else if f64_is_qnan v then 9
    else if f64_is_inf v then (if s then 0 else 7)
    else if f64_is_zero v then (if s then 3 else 4)
    else if f64_is_subnormal v then (if s then 2 else 5)
    else (if s then 1 else 6)
  in
  Z_to_bv 64 (Z.shiftl 1 bit).

(** ** FSGNJ / FSGNJN / FSGNJX *)

Definition eval_fsgnj32 (op : FpSgnjOp) (v1 v2 : word32) : word32 :=
  let s1 := f32_sign v1 in
  let s2 := f32_sign v2 in
  let s :=
    match op with
    | FpSGNJ  => s2
    | FpSGNJN => negb s2
    | FpSGNJX => xorb s1 s2
    end
  in
  bv_set_bit v1 31 s.

Definition eval_fsgnj64 (op : FpSgnjOp) (v1 v2 : word64) : word64 :=
  let s1 := f64_sign v1 in
  let s2 := f64_sign v2 in
  let s :=
    match op with
    | FpSGNJ  => s2
    | FpSGNJN => negb s2
    | FpSGNJX => xorb s1 s2
    end
  in
  bv_set_bit v1 63 s.

(** ** Dynamic Rounding Mode Resolution *)

Definition resolve_rm (instr_rm : bv 3) (fcsr : word32) : option RoundingMode :=
  let raw :=
    if bool_decide (bv_unsigned instr_rm = 7) then bv_extract 5 3 fcsr
    else instr_rm
  in
  rm_of_bv raw.

(** ** Parameterized IEEE-754 Scalar Kernel Interface

    Signatures match Sail's [riscv_f32*] / [riscv_f64*] primitives directly. *)

Class FloatOps : Type := {
  (* Binary32 arithmetic *)
  fp_f32_add    : RoundingMode -> word32 -> word32 -> fp_flags * word32;
  fp_f32_sub    : RoundingMode -> word32 -> word32 -> fp_flags * word32;
  fp_f32_mul    : RoundingMode -> word32 -> word32 -> fp_flags * word32;
  fp_f32_div    : RoundingMode -> word32 -> word32 -> fp_flags * word32;
  fp_f32_muladd : RoundingMode -> word32 -> word32 -> word32 -> fp_flags * word32;
  fp_f32_sqrt   : RoundingMode -> word32 -> fp_flags * word32;

  (* Binary64 arithmetic *)
  fp_f64_add    : RoundingMode -> word64 -> word64 -> fp_flags * word64;
  fp_f64_sub    : RoundingMode -> word64 -> word64 -> fp_flags * word64;
  fp_f64_mul    : RoundingMode -> word64 -> word64 -> fp_flags * word64;
  fp_f64_div    : RoundingMode -> word64 -> word64 -> fp_flags * word64;
  fp_f64_muladd : RoundingMode -> word64 -> word64 -> word64 -> fp_flags * word64;
  fp_f64_sqrt   : RoundingMode -> word64 -> fp_flags * word64;

  (* Comparisons *)
  fp_f32_eq     : word32 -> word32 -> fp_flags * bool;
  fp_f32_lt     : word32 -> word32 -> fp_flags * bool;
  fp_f32_le     : word32 -> word32 -> fp_flags * bool;
  fp_f32_lt_quiet : word32 -> word32 -> fp_flags * bool;

  fp_f64_eq     : word64 -> word64 -> fp_flags * bool;
  fp_f64_lt     : word64 -> word64 -> fp_flags * bool;
  fp_f64_le     : word64 -> word64 -> fp_flags * bool;
  fp_f64_lt_quiet : word64 -> word64 -> fp_flags * bool;

  (* Float <-> Float conversions *)
  fp_f32_to_f64 : RoundingMode -> word32 -> fp_flags * word64;
  fp_f64_to_f32 : RoundingMode -> word64 -> fp_flags * word32;

  (* Float -> Integer conversions *)
  fp_f32_to_i32 : RoundingMode -> word32 -> fp_flags * word32;
  fp_f32_to_u32 : RoundingMode -> word32 -> fp_flags * word32;
  fp_f32_to_i64 : RoundingMode -> word32 -> fp_flags * word64;
  fp_f32_to_u64 : RoundingMode -> word32 -> fp_flags * word64;

  fp_f64_to_i32 : RoundingMode -> word64 -> fp_flags * word32;
  fp_f64_to_u32 : RoundingMode -> word64 -> fp_flags * word32;
  fp_f64_to_i64 : RoundingMode -> word64 -> fp_flags * word64;
  fp_f64_to_u64 : RoundingMode -> word64 -> fp_flags * word64;

  (* Integer -> Float conversions *)
  fp_i32_to_f32 : RoundingMode -> word32 -> fp_flags * word32;
  fp_u32_to_f32 : RoundingMode -> word32 -> fp_flags * word32;
  fp_i64_to_f32 : RoundingMode -> word64 -> fp_flags * word32;
  fp_u64_to_f32 : RoundingMode -> word64 -> fp_flags * word32;

  fp_i32_to_f64 : RoundingMode -> word32 -> fp_flags * word64;
  fp_u32_to_f64 : RoundingMode -> word32 -> fp_flags * word64;
  fp_i64_to_f64 : RoundingMode -> word64 -> fp_flags * word64;
  fp_u64_to_f64 : RoundingMode -> word64 -> fp_flags * word64;
}.

(** Ordered comparison for minNum/maxNum. The instruction handles NaNs and
    a pair of signed zeros before calling this comparison. *)
Definition fp_minmax_ordered_le sx sy (ex ey mx my : Z) :=
  match sx, sy with
  | false, false => if ex =? ey then mx <=? my else ex <? ey
  | true, true => if ex =? ey then mx >=? my else ex >? ey
  | true, false => true
  | false, true => false
  end.

Definition f32_minmax_ordered_le (x y : word32) : bool :=
  fp_minmax_ordered_le (f32_sign x) (f32_sign y)
    (f32_exp x) (f32_exp y) (f32_frac x) (f32_frac y).

Definition f64_minmax_ordered_le (x y : word64) : bool :=
  fp_minmax_ordered_le (f64_sign x) (f64_sign y)
    (f64_exp x) (f64_exp y) (f64_frac x) (f64_frac y).

(** ** RISC-V FMIN / FMAX (IEEE 754-2008 minNum/maxNum with -0.0 < +0.0) *)

Section FMinMax.
  Definition eval_fmin32 (v1 v2 : word32) : fp_flags * word32 :=
    let nv := if f32_is_snan v1 || f32_is_snan v2 then fflag_NV else fflag_NONE in
    if f32_is_nan v1 && f32_is_nan v2 then (nv, canon_nan32)
    else if f32_is_nan v1 then (nv, v2)
    else if f32_is_nan v2 then (nv, v1)
    else if f32_is_zero v1 && f32_is_zero v2 then
      (nv, if f32_sign v1 then v1 else v2)
    else
      (nv, if f32_minmax_ordered_le v1 v2 then v1 else v2).

  Definition eval_fmax32 (v1 v2 : word32) : fp_flags * word32 :=
    let nv := if f32_is_snan v1 || f32_is_snan v2 then fflag_NV else fflag_NONE in
    if f32_is_nan v1 && f32_is_nan v2 then (nv, canon_nan32)
    else if f32_is_nan v1 then (nv, v2)
    else if f32_is_nan v2 then (nv, v1)
    else if f32_is_zero v1 && f32_is_zero v2 then
      (nv, if f32_sign v1 then v2 else v1)
    else
      (nv, if f32_minmax_ordered_le v2 v1 then v1 else v2).

  Definition eval_fmin64 (v1 v2 : word64) : fp_flags * word64 :=
    let nv := if f64_is_snan v1 || f64_is_snan v2 then fflag_NV else fflag_NONE in
    if f64_is_nan v1 && f64_is_nan v2 then (nv, canon_nan64)
    else if f64_is_nan v1 then (nv, v2)
    else if f64_is_nan v2 then (nv, v1)
    else if f64_is_zero v1 && f64_is_zero v2 then
      (nv, if f64_sign v1 then v1 else v2)
    else
      (nv, if f64_minmax_ordered_le v1 v2 then v1 else v2).

  Definition eval_fmax64 (v1 v2 : word64) : fp_flags * word64 :=
    let nv := if f64_is_snan v1 || f64_is_snan v2 then fflag_NV else fflag_NONE in
    if f64_is_nan v1 && f64_is_nan v2 then (nv, canon_nan64)
    else if f64_is_nan v1 then (nv, v2)
    else if f64_is_nan v2 then (nv, v1)
    else if f64_is_zero v1 && f64_is_zero v2 then
      (nv, if f64_sign v1 then v2 else v1)
    else
      (nv, if f64_minmax_ordered_le v2 v1 then v1 else v2).
End FMinMax.

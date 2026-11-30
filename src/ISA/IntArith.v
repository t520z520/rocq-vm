From Stdlib Require Import ZArith Bool.
From stdpp Require Import base numbers bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast.

Open Scope Z_scope.

(** * Pure RV64I / M / A Integer Arithmetic Evaluators *)

Definition eval_branch (op : BranchOp) (v1 v2 : word64) : bool :=
  match op with
  | BrEQ  => bool_decide (v1 = v2)
  | BrNE  => bool_decide (v1 <> v2)
  | BrLT  => bool_decide (bv_signed v1 < bv_signed v2)
  | BrGE  => bool_decide (bv_signed v1 >= bv_signed v2)
  | BrLTU => bool_decide (bv_unsigned v1 < bv_unsigned v2)
  | BrGEU => bool_decide (bv_unsigned v1 >= bv_unsigned v2)
  end.

Definition eval_alu64 (op : AluOp) (v1 v2 : word64) : word64 :=
  let shamt := Z_to_bv 64 (bv_unsigned (bv_extract 0 6 v2)) in
  match op with
  | AluADD  => bv_add v1 v2
  | AluSUB  => bv_sub v1 v2
  | AluSLL  => bv_shiftl v1 shamt
  | AluSLT  => bool_to_bv 64 (bool_decide (bv_signed v1 < bv_signed v2))
  | AluSLTU => bool_to_bv 64 (bool_decide (bv_unsigned v1 < bv_unsigned v2))
  | AluXOR  => bv_xor v1 v2
  | AluSRL  => bv_shiftr v1 shamt
  | AluSRA  => bv_ashiftr v1 shamt
  | AluOR   => bv_or v1 v2
  | AluAND  => bv_and v1 v2
  end.

Definition eval_alu32 (op : Alu32Op) (v1 v2 : word64) : word64 :=
  let a := bv_extract 0 32 v1 in
  let b := bv_extract 0 32 v2 in
  let shamt := Z_to_bv 32 (bv_unsigned (bv_extract 0 5 v2)) in
  let res32 :=
    match op with
    | Alu32ADD => bv_add a b
    | Alu32SUB => bv_sub a b
    | Alu32SLL => bv_shiftl a shamt
    | Alu32SRL => bv_shiftr a shamt
    | Alu32SRA => bv_ashiftr a shamt
    end
  in
  bv_sign_extend 64 res32.

(** Truncating-toward-zero signed division & remainder with exact RISC-V
    edge-case semantics (division by zero and INT_MIN / -1). *)
Definition riscv_div_signed (w : N) (a b : bv w) : bv w :=
  let sa := bv_signed a in
  let sb := bv_signed b in
  let min_val := - (2 ^ (Z.of_N w - 1)) in
  if bool_decide (sb = 0) then Z_to_bv w (-1)
  else if bool_decide (sa = min_val /\ sb = -1) then Z_to_bv w min_val
  else Z_to_bv w (Z.quot sa sb).

Definition riscv_rem_signed (w : N) (a b : bv w) : bv w :=
  let sa := bv_signed a in
  let sb := bv_signed b in
  let min_val := - (2 ^ (Z.of_N w - 1)) in
  if bool_decide (sb = 0) then a
  else if bool_decide (sa = min_val /\ sb = -1) then Z_to_bv w 0
  else Z_to_bv w (Z.rem sa sb).

Definition riscv_div_unsigned (w : N) (a b : bv w) : bv w :=
  let ua := bv_unsigned a in
  let ub := bv_unsigned b in
  if bool_decide (ub = 0) then Z_to_bv w (-1)
  else Z_to_bv w (Z.div ua ub).

Definition riscv_rem_unsigned (w : N) (a b : bv w) : bv w :=
  let ua := bv_unsigned a in
  let ub := bv_unsigned b in
  if bool_decide (ub = 0) then a
  else Z_to_bv w (Z.modulo ua ub).

Definition eval_muldiv64 (op : MulDivOp) (v1 v2 : word64) : word64 :=
  match op with
  | MdMUL    => bv_mul v1 v2
  | MdMULH   => Z_to_bv 64 (Z.shiftr (bv_signed v1 * bv_signed v2) 64)
  | MdMULHSU => Z_to_bv 64 (Z.shiftr (bv_signed v1 * bv_unsigned v2) 64)
  | MdMULHU  => Z_to_bv 64 (Z.shiftr (bv_unsigned v1 * bv_unsigned v2) 64)
  | MdDIV    => riscv_div_signed 64 v1 v2
  | MdDIVU   => riscv_div_unsigned 64 v1 v2
  | MdREM    => riscv_rem_signed 64 v1 v2
  | MdREMU   => riscv_rem_unsigned 64 v1 v2
  end.

Definition eval_muldiv32 (op : MulDiv32Op) (v1 v2 : word64) : word64 :=
  let a := bv_extract 0 32 v1 in
  let b := bv_extract 0 32 v2 in
  let res32 :=
    match op with
    | Md32MUL  => bv_mul a b
    | Md32DIV  => riscv_div_signed 32 a b
    | Md32DIVU => riscv_div_unsigned 32 a b
    | Md32REM  => riscv_rem_signed 32 a b
    | Md32REMU => riscv_rem_unsigned 32 a b
    end
  in
  bv_sign_extend 64 res32.

(** Evaluate an Atomic Memory Operation (Zaamo) at 32-bit or 64-bit width. *)
Definition eval_amo (aw : AtomicWidth) (op : AmoOp) (mem_val rs2_val : word64) : word64 :=
  match aw with
  | AW4 =>
      let m := bv_extract 0 32 mem_val in
      let r := bv_extract 0 32 rs2_val in
      let res :=
        match op with
        | AmoSwap => r
        | AmoAdd  => bv_add m r
        | AmoXor  => bv_xor m r
        | AmoAnd  => bv_and m r
        | AmoOr   => bv_or m r
        | AmoMin  => if bool_decide (bv_signed m < bv_signed r) then m else r
        | AmoMax  => if bool_decide (bv_signed m > bv_signed r) then m else r
        | AmoMinu => if bool_decide (bv_unsigned m < bv_unsigned r) then m else r
        | AmoMaxu => if bool_decide (bv_unsigned m > bv_unsigned r) then m else r
        end
      in
      bv_zero_extend 64 res
  | AW8 =>
      match op with
      | AmoSwap => rs2_val
      | AmoAdd  => bv_add mem_val rs2_val
      | AmoXor  => bv_xor mem_val rs2_val
      | AmoAnd  => bv_and mem_val rs2_val
      | AmoOr   => bv_or mem_val rs2_val
      | AmoMin  => if bool_decide (bv_signed mem_val < bv_signed rs2_val) then mem_val else rs2_val
      | AmoMax  => if bool_decide (bv_signed mem_val > bv_signed rs2_val) then mem_val else rs2_val
      | AmoMinu => if bool_decide (bv_unsigned mem_val < bv_unsigned rs2_val) then mem_val else rs2_val
      | AmoMaxu => if bool_decide (bv_unsigned mem_val > bv_unsigned rs2_val) then mem_val else rs2_val
      end
  end.

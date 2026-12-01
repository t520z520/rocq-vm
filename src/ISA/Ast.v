From Stdlib Require Import ZArith Bool.
From stdpp Require Import base numbers bitvector.definitions.
From RocqVM.Base Require Import Types.

(** * Family-Grouped Instruction AST for RVA20S64

    Both 32-bit standard instructions and 16-bit compressed (RVC: Zca + Zcd)
    instructions decode into this single canonical AST. *)

Inductive BranchOp : Type :=
| BrEQ | BrNE | BrLT | BrGE | BrLTU | BrGEU.

Inductive AluOp : Type :=
| AluADD | AluSUB | AluSLL | AluSLT | AluSLTU
| AluXOR | AluSRL | AluSRA | AluOR  | AluAND.

Inductive Alu32Op : Type :=
| Alu32ADD | Alu32SUB | Alu32SLL | Alu32SRL | Alu32SRA.

Inductive MulDivOp : Type :=
| MdMUL | MdMULH | MdMULHSU | MdMULHU
| MdDIV | MdDIVU | MdREM    | MdREMU.

Inductive MulDiv32Op : Type :=
| Md32MUL | Md32DIV | Md32DIVU | Md32REM | Md32REMU.

(** B extension: Zba + Zbb + Zbs *)
Inductive BitmanipBinOp : Type :=
(* Zba *)
| BmSH1ADD | BmSH2ADD | BmSH3ADD
| BmADDUW | BmSH1ADDUW | BmSH2ADDUW | BmSH3ADDUW | BmSLLIUW
(* Zbb *)
| BmANDN | BmORN | BmXNOR
| BmMAX | BmMAXU | BmMIN | BmMINU
| BmROL | BmROR | BmROLW | BmRORW
(* Zbs *)
| BmBCLR | BmBEXT | BmBINV | BmBSET.

Inductive BitmanipUnOp : Type :=
(* Zbb unary *)
| BmCLZ | BmCTZ | BmCPOP
| BmCLZW | BmCTZW | BmCPOPW
| BmSEXTB | BmSEXTH | BmZEXTH
| BmORCB | BmREV8.

Inductive FpWidth : Type :=
| Fp32
| Fp64.

Inductive FpFmaOp : Type :=
| FmaMADD | FmaMSUB | FmaNMSUB | FmaNMADD.

Inductive FpArithOp : Type :=
| FpADD | FpSUB | FpMUL | FpDIV.

Inductive FpSgnjOp : Type :=
| FpSGNJ | FpSGNJN | FpSGNJX.

Inductive FpMinMaxOp : Type :=
| FpMIN | FpMAX.

Inductive FpCmpOp : Type :=
| FpEQ | FpLT | FpLE.

Inductive FpIntFmt : Type :=
| FmtI32 | FmtU32 | FmtI64 | FmtU64.

Inductive CsrOp : Type :=
| CsrRW | CsrRS | CsrRC.

Inductive AtomicWidth : Type :=
| AW4 | AW8.

Definition atomic_width_to_access (aw : AtomicWidth) : AccessWidth :=
  match aw with
  | AW4 => W4
  | AW8 => W8
  end.

Inductive Instr : Type :=
(* Upper immediates & jumps *)
| I_LUI      (rd : reg_id) (imm : word64)
| I_AUIPC    (rd : reg_id) (imm : word64)
| I_JAL      (rd : reg_id) (imm : word64)
| I_JALR     (rd rs1 : reg_id) (imm : word64)

(* Conditional branches *)
| I_Branch   (op : BranchOp) (rs1 rs2 : reg_id) (imm : word64)

(* Integer ALU (64-bit and 32-bit W variants) *)
| I_OpImm    (op : AluOp) (rd rs1 : reg_id) (imm : word64)
| I_Op       (op : AluOp) (rd rs1 rs2 : reg_id)
| I_OpImm32  (op : Alu32Op) (rd rs1 : reg_id) (imm : word64)
| I_Op32     (op : Alu32Op) (rd rs1 rs2 : reg_id)

(* M extension *)
| I_MulDiv   (op : MulDivOp) (rd rs1 rs2 : reg_id)
| I_MulDiv32 (op : MulDiv32Op) (rd rs1 rs2 : reg_id)

(* B extension: Zba + Zbb + Zbs *)
| I_Bitmanip    (op : BitmanipBinOp) (rd rs1 rs2 : reg_id)
| I_BitmanipImm (op : BitmanipBinOp) (rd rs1 : reg_id) (imm : word64)
| I_BitmanipUn  (op : BitmanipUnOp)  (rd rs1 : reg_id)

(* Integer loads & stores *)
| I_Load     (w : AccessWidth) (signed : bool) (rd rs1 : reg_id) (imm : word64)
| I_Store    (w : AccessWidth) (rs1 rs2 : reg_id) (imm : word64)

(* A extension: Zalrsc & Zaamo *)
| I_LR       (aw : AtomicWidth) (aq rl : bool) (rd rs1 : reg_id)
| I_SC       (aw : AtomicWidth) (aq rl : bool) (rd rs1 rs2 : reg_id)
| I_AMO      (aw : AtomicWidth) (op : AmoOp) (aq rl : bool) (rd rs1 rs2 : reg_id)

(* F & D extensions *)
| I_FLoad    (fw : FpWidth) (frd : freg_id) (rs1 : reg_id) (imm : word64)
| I_FStore   (fw : FpWidth) (rs1 : reg_id) (frs2 : freg_id) (imm : word64)
| I_FFma     (fw : FpWidth) (op : FpFmaOp) (rm : bv 3) (frd frs1 frs2 frs3 : freg_id)
| I_FArith   (fw : FpWidth) (op : FpArithOp) (rm : bv 3) (frd frs1 frs2 : freg_id)
| I_FSqrt    (fw : FpWidth) (rm : bv 3) (frd frs1 : freg_id)
| I_FSgnj    (fw : FpWidth) (op : FpSgnjOp) (frd frs1 frs2 : freg_id)
| I_FMinMax  (fw : FpWidth) (op : FpMinMaxOp) (frd frs1 frs2 : freg_id)
| I_FCmp     (fw : FpWidth) (op : FpCmpOp) (rd : reg_id) (frs1 frs2 : freg_id)
| I_FClass   (fw : FpWidth) (rd : reg_id) (frs1 : freg_id)
| I_FCvtFF   (dst_w : FpWidth) (rm : bv 3) (frd frs1 : freg_id)
| I_FCvtFToI (fw : FpWidth) (fmt : FpIntFmt) (rm : bv 3) (rd : reg_id) (frs1 : freg_id)
| I_FCvtIToF (fw : FpWidth) (fmt : FpIntFmt) (rm : bv 3) (frd : freg_id) (rs1 : reg_id)
| I_FMvFToX  (fw : FpWidth) (rd : reg_id) (frs1 : freg_id)
| I_FMvXToF  (fw : FpWidth) (frd : freg_id) (rs1 : reg_id)

(* Memory & instruction fences *)
| I_Fence    (fm : bv 4) (pred succ : bv 4)
| I_FenceI

(* Zicsr *)
| I_CSRReg   (op : CsrOp) (rd rs1 : reg_id) (csr : csr_addr)
| I_CSRImm   (op : CsrOp) (rd : reg_id) (uimm : bv 5) (csr : csr_addr)

(* Privileged & system instructions *)
| I_ECall
| I_EBreak
| I_MRet
| I_SRet
| I_WFI
| I_SFenceVMA (rs1 rs2 : reg_id).

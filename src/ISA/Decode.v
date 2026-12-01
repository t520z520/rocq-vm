From Stdlib Require Import ZArith Bool.
From stdpp Require Import base numbers bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast.

Open Scope Z_scope.

(** * Complete RV64IMAFDC + Zicsr + Zifencei + Privileged Decoder

    Covers:
    - All 32-bit mandatory RVA20S64 instructions ([decode32])
    - All 16-bit compressed instructions in Zca + Zcd ([decode16]) *)

(** ** 32-bit Immediate Extractors *)

Definition imm_I (w : word32) : word64 :=
  sext64 (bv_extract 20 12 w).

Definition imm_S (w : word32) : word64 :=
  let hi := bv_extract 25 7 w in
  let lo := bv_extract 7 5 w in
  sext64 (bv_concat 12 hi lo).

Definition imm_B (w : word32) : word64 :=
  let b12   := bv_extract 31 1 w in
  let b10_5 := bv_extract 25 6 w in
  let b4_1  := bv_extract 8 4 w in
  let b11   := bv_extract 7 1 w in
  let z0    := Z_to_bv 1 0 in
  sext64 (bv_concat 13 b12 (bv_concat 12 b11 (bv_concat 11 b10_5 (bv_concat 5 b4_1 z0)))).

Definition imm_U (w : word32) : word64 :=
  sext64 (bv_concat 32 (bv_extract 12 20 w) (Z_to_bv 12 0)).

Definition imm_J (w : word32) : word64 :=
  let b20    := bv_extract 31 1 w in
  let b10_1  := bv_extract 21 10 w in
  let b11    := bv_extract 20 1 w in
  let b19_12 := bv_extract 12 8 w in
  let z0     := Z_to_bv 1 0 in
  sext64 (bv_concat 21 b20 (bv_concat 20 b19_12 (bv_concat 12 b11 (bv_concat 11 b10_1 z0)))).

(** ** 32-bit Standard Instruction Decoder *)

Definition decode_amo_op (f5 : Z) : option AmoOp :=
  match f5 with
  | 0x01 => Some AmoSwap
  | 0x00 => Some AmoAdd
  | 0x04 => Some AmoXor
  | 0x0C => Some AmoAnd
  | 0x08 => Some AmoOr
  | 0x10 => Some AmoMin
  | 0x14 => Some AmoMax
  | 0x18 => Some AmoMinu
  | 0x1C => Some AmoMaxu
  | _    => None
  end.

Definition decode_fp_width (fmt : Z) : option FpWidth :=
  match fmt with
  | 0 => Some Fp32
  | 1 => Some Fp64
  | _ => None
  end.

Definition decode_fp_int_fmt (rs2 : Z) : option FpIntFmt :=
  match rs2 with
  | 0 => Some FmtI32
  | 1 => Some FmtU32
  | 2 => Some FmtI64
  | 3 => Some FmtU64
  | _ => None
  end.

Definition decode32 (w : word32) : option Instr :=
  let opcode := bv_unsigned (bv_extract 0 7 w) in
  let rd     := bv_extract 7 5 w in
  let funct3 := bv_unsigned (bv_extract 12 3 w) in
  let rs1    := bv_extract 15 5 w in
  let rs2    := bv_extract 20 5 w in
  let funct7 := bv_unsigned (bv_extract 25 7 w) in
  let funct5 := bv_unsigned (bv_extract 27 5 w) in
  let fmt    := bv_unsigned (bv_extract 25 2 w) in
  let rs3    := bv_extract 27 5 w in
  let rm     := bv_extract 12 3 w in
  match opcode with
  (* LUI *)
  | 0x37 => Some (I_LUI rd (imm_U w))
  (* AUIPC *)
  | 0x17 => Some (I_AUIPC rd (imm_U w))
  (* JAL *)
  | 0x6F => Some (I_JAL rd (imm_J w))
  (* JALR *)
  | 0x67 =>
      if bool_decide (funct3 = 0) then Some (I_JALR rd rs1 (imm_I w))
      else None
  (* BRANCH *)
  | 0x63 =>
      let imm := imm_B w in
      match funct3 with
      | 0 => Some (I_Branch BrEQ  rs1 rs2 imm)
      | 1 => Some (I_Branch BrNE  rs1 rs2 imm)
      | 4 => Some (I_Branch BrLT  rs1 rs2 imm)
      | 5 => Some (I_Branch BrGE  rs1 rs2 imm)
      | 6 => Some (I_Branch BrLTU rs1 rs2 imm)
      | 7 => Some (I_Branch BrGEU rs1 rs2 imm)
      | _ => None
      end
  (* LOAD *)
  | 0x03 =>
      let imm := imm_I w in
      match funct3 with
      | 0 => Some (I_Load W1 true  rd rs1 imm)
      | 1 => Some (I_Load W2 true  rd rs1 imm)
      | 2 => Some (I_Load W4 true  rd rs1 imm)
      | 3 => Some (I_Load W8 true  rd rs1 imm)
      | 4 => Some (I_Load W1 false rd rs1 imm)
      | 5 => Some (I_Load W2 false rd rs1 imm)
      | 6 => Some (I_Load W4 false rd rs1 imm)
      | _ => None
      end
  (* LOAD-FP *)
  | 0x07 =>
      let imm := imm_I w in
      match funct3 with
      | 2 => Some (I_FLoad Fp32 rd rs1 imm)
      | 3 => Some (I_FLoad Fp64 rd rs1 imm)
      | _ => None
      end
  (* MISC-MEM: FENCE / FENCE.I *)
  | 0x0F =>
      match funct3 with
      | 0 =>
          let fm   := bv_extract 28 4 w in
          let pred := bv_extract 24 4 w in
          let succ := bv_extract 20 4 w in
          Some (I_Fence fm pred succ)
      | 1 => Some I_FenceI
      | _ => None
      end
  (* OP-IMM (+ Zbb/Zbs) *)
  | 0x13 =>
      let imm := imm_I w in
      let imm12 := bv_unsigned (bv_extract 20 12 w) in
      let shamt6 := zext64 (bv_extract 20 6 w) in
      let f6 := bv_unsigned (bv_extract 26 6 w) in
      match funct3 with
      | 0 => Some (I_OpImm AluADD  rd rs1 imm)
      | 2 => Some (I_OpImm AluSLT  rd rs1 imm)
      | 3 => Some (I_OpImm AluSLTU rd rs1 imm)
      | 4 => Some (I_OpImm AluXOR  rd rs1 imm)
      | 6 => Some (I_OpImm AluOR   rd rs1 imm)
      | 7 => Some (I_OpImm AluAND  rd rs1 imm)
      | 1 =>
          if bool_decide (f6 = 0x00) then Some (I_OpImm AluSLL rd rs1 shamt6)
          else if bool_decide (imm12 = 0x600) then Some (I_BitmanipUn BmCLZ rd rs1)
          else if bool_decide (imm12 = 0x601) then Some (I_BitmanipUn BmCTZ rd rs1)
          else if bool_decide (imm12 = 0x602) then Some (I_BitmanipUn BmCPOP rd rs1)
          else if bool_decide (imm12 = 0x604) then Some (I_BitmanipUn BmSEXTB rd rs1)
          else if bool_decide (imm12 = 0x605) then Some (I_BitmanipUn BmSEXTH rd rs1)
          else if bool_decide (f6 = 0x0A) then Some (I_BitmanipImm BmBSET rd rs1 shamt6)
          else if bool_decide (f6 = 0x12) then Some (I_BitmanipImm BmBCLR rd rs1 shamt6)
          else if bool_decide (f6 = 0x1A) then Some (I_BitmanipImm BmBINV rd rs1 shamt6)
          else None
      | 5 =>
          if bool_decide (f6 = 0x00) then Some (I_OpImm AluSRL rd rs1 shamt6)
          else if bool_decide (f6 = 0x10) then Some (I_OpImm AluSRA rd rs1 shamt6)
          else if bool_decide (f6 = 0x18) then Some (I_BitmanipImm BmROR rd rs1 shamt6)
          else if bool_decide (f6 = 0x12) then Some (I_BitmanipImm BmBEXT rd rs1 shamt6)
          else if bool_decide (imm12 = 0x287) then Some (I_BitmanipUn BmORCB rd rs1)
          else if bool_decide (imm12 = 0x6B8) then Some (I_BitmanipUn BmREV8 rd rs1)
          else None
      | _ => None
      end
  (* OP-IMM-32 (+ Zba/Zbb) *)
  | 0x1B =>
      let imm := imm_I w in
      let imm12 := bv_unsigned (bv_extract 20 12 w) in
      let shamt6 := zext64 (bv_extract 20 6 w) in
      let shamt5 := zext64 (bv_extract 20 5 w) in
      let f6 := bv_unsigned (bv_extract 26 6 w) in
      match funct3 with
      | 0 => Some (I_OpImm32 Alu32ADD rd rs1 imm)
      | 1 =>
          if bool_decide (funct7 = 0x00) then Some (I_OpImm32 Alu32SLL rd rs1 shamt5)
          else if bool_decide (f6 = 0x02) then Some (I_BitmanipImm BmSLLIUW rd rs1 shamt6)
          else if bool_decide (imm12 = 0x600) then Some (I_BitmanipUn BmCLZW rd rs1)
          else if bool_decide (imm12 = 0x601) then Some (I_BitmanipUn BmCTZW rd rs1)
          else if bool_decide (imm12 = 0x602) then Some (I_BitmanipUn BmCPOPW rd rs1)
          else None
      | 5 =>
          if bool_decide (funct7 = 0x00) then Some (I_OpImm32 Alu32SRL rd rs1 shamt5)
          else if bool_decide (funct7 = 0x20) then Some (I_OpImm32 Alu32SRA rd rs1 shamt5)
          else if bool_decide (funct7 = 0x30) then Some (I_BitmanipImm BmRORW rd rs1 shamt5)
          else None
      | _ => None
      end
  (* STORE *)
  | 0x23 =>
      let imm := imm_S w in
      match funct3 with
      | 0 => Some (I_Store W1 rs1 rs2 imm)
      | 1 => Some (I_Store W2 rs1 rs2 imm)
      | 2 => Some (I_Store W4 rs1 rs2 imm)
      | 3 => Some (I_Store W8 rs1 rs2 imm)
      | _ => None
      end
  (* STORE-FP *)
  | 0x27 =>
      let imm := imm_S w in
      match funct3 with
      | 2 => Some (I_FStore Fp32 rs1 rs2 imm)
      | 3 => Some (I_FStore Fp64 rs1 rs2 imm)
      | _ => None
      end
  (* AMO *)
  | 0x2F =>
      let aq := bv_bit w 26 in
      let rl := bv_bit w 25 in
      let aw_opt :=
        match funct3 with
        | 2 => Some AW4
        | 3 => Some AW8
        | _ => None
        end
      in
      match aw_opt with
      | None => None
      | Some aw =>
          if bool_decide (funct5 = 0x02) then
            if bool_decide (bv_unsigned rs2 = 0) then Some (I_LR aw aq rl rd rs1) else None
          else if bool_decide (funct5 = 0x03) then
            Some (I_SC aw aq rl rd rs1 rs2)
          else
            match decode_amo_op funct5 with
            | Some op => Some (I_AMO aw op aq rl rd rs1 rs2)
            | None => None
            end
      end
  (* OP (RV64I + M + Zba/Zbb/Zbs) *)
  | 0x33 =>
      if bool_decide (funct7 = 0x00) then
        match funct3 with
        | 0 => Some (I_Op AluADD  rd rs1 rs2)
        | 1 => Some (I_Op AluSLL  rd rs1 rs2)
        | 2 => Some (I_Op AluSLT  rd rs1 rs2)
        | 3 => Some (I_Op AluSLTU rd rs1 rs2)
        | 4 => Some (I_Op AluXOR  rd rs1 rs2)
        | 5 => Some (I_Op AluSRL  rd rs1 rs2)
        | 6 => Some (I_Op AluOR   rd rs1 rs2)
        | 7 => Some (I_Op AluAND  rd rs1 rs2)
        | _ => None
        end
      else if bool_decide (funct7 = 0x20) then
        match funct3 with
        | 0 => Some (I_Op AluSUB rd rs1 rs2)
        | 4 => Some (I_Bitmanip BmXNOR rd rs1 rs2)
        | 5 => Some (I_Op AluSRA rd rs1 rs2)
        | 6 => Some (I_Bitmanip BmORN  rd rs1 rs2)
        | 7 => Some (I_Bitmanip BmANDN rd rs1 rs2)
        | _ => None
        end
      else if bool_decide (funct7 = 0x01) then
        match funct3 with
        | 0 => Some (I_MulDiv MdMUL    rd rs1 rs2)
        | 1 => Some (I_MulDiv MdMULH   rd rs1 rs2)
        | 2 => Some (I_MulDiv MdMULHSU rd rs1 rs2)
        | 3 => Some (I_MulDiv MdMULHU  rd rs1 rs2)
        | 4 => Some (I_MulDiv MdDIV    rd rs1 rs2)
        | 5 => Some (I_MulDiv MdDIVU   rd rs1 rs2)
        | 6 => Some (I_MulDiv MdREM    rd rs1 rs2)
        | 7 => Some (I_MulDiv MdREMU   rd rs1 rs2)
        | _ => None
        end
      else if bool_decide (funct7 = 0x05) then
        match funct3 with
        | 4 => Some (I_Bitmanip BmMIN  rd rs1 rs2)
        | 5 => Some (I_Bitmanip BmMINU rd rs1 rs2)
        | 6 => Some (I_Bitmanip BmMAX  rd rs1 rs2)
        | 7 => Some (I_Bitmanip BmMAXU rd rs1 rs2)
        | _ => None
        end
      else if bool_decide (funct7 = 0x10) then
        match funct3 with
        | 2 => Some (I_Bitmanip BmSH1ADD rd rs1 rs2)
        | 4 => Some (I_Bitmanip BmSH2ADD rd rs1 rs2)
        | 6 => Some (I_Bitmanip BmSH3ADD rd rs1 rs2)
        | _ => None
        end
      else if bool_decide (funct7 = 0x14) then
        if bool_decide (funct3 = 1) then Some (I_Bitmanip BmBSET rd rs1 rs2) else None
      else if bool_decide (funct7 = 0x24) then
        match funct3 with
        | 1 => Some (I_Bitmanip BmBCLR rd rs1 rs2)
        | 5 => Some (I_Bitmanip BmBEXT rd rs1 rs2)
        | _ => None
        end
      else if bool_decide (funct7 = 0x30) then
        match funct3 with
        | 1 => Some (I_Bitmanip BmROL rd rs1 rs2)
        | 5 => Some (I_Bitmanip BmROR rd rs1 rs2)
        | _ => None
        end
      else if bool_decide (funct7 = 0x34) then
        if bool_decide (funct3 = 1) then Some (I_Bitmanip BmBINV rd rs1 rs2) else None
      else None
  (* OP-32 (RV64I + M + Zba/Zbb) *)
  | 0x3B =>
      if bool_decide (funct7 = 0x00) then
        match funct3 with
        | 0 => Some (I_Op32 Alu32ADD rd rs1 rs2)
        | 1 => Some (I_Op32 Alu32SLL rd rs1 rs2)
        | 5 => Some (I_Op32 Alu32SRL rd rs1 rs2)
        | _ => None
        end
      else if bool_decide (funct7 = 0x20) then
        match funct3 with
        | 0 => Some (I_Op32 Alu32SUB rd rs1 rs2)
        | 5 => Some (I_Op32 Alu32SRA rd rs1 rs2)
        | _ => None
        end
      else if bool_decide (funct7 = 0x01) then
        match funct3 with
        | 0 => Some (I_MulDiv32 Md32MUL  rd rs1 rs2)
        | 4 => Some (I_MulDiv32 Md32DIV  rd rs1 rs2)
        | 5 => Some (I_MulDiv32 Md32DIVU rd rs1 rs2)
        | 6 => Some (I_MulDiv32 Md32REM  rd rs1 rs2)
        | 7 => Some (I_MulDiv32 Md32REMU rd rs1 rs2)
        | _ => None
        end
      else if bool_decide (funct7 = 0x04) then
        match funct3 with
        | 0 => Some (I_Bitmanip BmADDUW rd rs1 rs2)
        | 4 => if bool_decide (bv_unsigned rs2 = 0) then Some (I_BitmanipUn BmZEXTH rd rs1) else None
        | _ => None
        end
      else if bool_decide (funct7 = 0x10) then
        match funct3 with
        | 2 => Some (I_Bitmanip BmSH1ADDUW rd rs1 rs2)
        | 4 => Some (I_Bitmanip BmSH2ADDUW rd rs1 rs2)
        | 6 => Some (I_Bitmanip BmSH3ADDUW rd rs1 rs2)
        | _ => None
        end
      else if bool_decide (funct7 = 0x30) then
        match funct3 with
        | 1 => Some (I_Bitmanip BmROLW rd rs1 rs2)
        | 5 => Some (I_Bitmanip BmRORW rd rs1 rs2)
        | _ => None
        end
      else None
  (* FMA: MADD / MSUB / NMSUB / NMADD *)
  | 0x43 =>
      match decode_fp_width fmt with
      | Some fw => Some (I_FFma fw FmaMADD rm rd rs1 rs2 rs3)
      | None => None
      end
  | 0x47 =>
      match decode_fp_width fmt with
      | Some fw => Some (I_FFma fw FmaMSUB rm rd rs1 rs2 rs3)
      | None => None
      end
  | 0x4B =>
      match decode_fp_width fmt with
      | Some fw => Some (I_FFma fw FmaNMSUB rm rd rs1 rs2 rs3)
      | None => None
      end
  | 0x4F =>
      match decode_fp_width fmt with
      | Some fw => Some (I_FFma fw FmaNMADD rm rd rs1 rs2 rs3)
      | None => None
      end
  (* OP-FP *)
  | 0x53 =>
      match decode_fp_width fmt with
      | None => None
      | Some fw =>
          match funct5 with
          | 0x00 => Some (I_FArith fw FpADD rm rd rs1 rs2)
          | 0x01 => Some (I_FArith fw FpSUB rm rd rs1 rs2)
          | 0x02 => Some (I_FArith fw FpMUL rm rd rs1 rs2)
          | 0x03 => Some (I_FArith fw FpDIV rm rd rs1 rs2)
          | 0x0B =>
              if bool_decide (bv_unsigned rs2 = 0) then Some (I_FSqrt fw rm rd rs1) else None
          | 0x04 =>
              match funct3 with
              | 0 => Some (I_FSgnj fw FpSGNJ  rd rs1 rs2)
              | 1 => Some (I_FSgnj fw FpSGNJN rd rs1 rs2)
              | 2 => Some (I_FSgnj fw FpSGNJX rd rs1 rs2)
              | _ => None
              end
          | 0x05 =>
              match funct3 with
              | 0 => Some (I_FMinMax fw FpMIN rd rs1 rs2)
              | 1 => Some (I_FMinMax fw FpMAX rd rs1 rs2)
              | _ => None
              end
          | 0x08 =>
              (* FCVT.S.D (fw=Fp32, rs2=1) and FCVT.D.S (fw=Fp64, rs2=0) *)
              match fw, bv_unsigned rs2 with
              | Fp32, 1 => Some (I_FCvtFF Fp32 rm rd rs1)
              | Fp64, 0 => Some (I_FCvtFF Fp64 rm rd rs1)
              | _, _ => None
              end
          | 0x14 =>
              match funct3 with
              | 0 => Some (I_FCmp fw FpLE rd rs1 rs2)
              | 1 => Some (I_FCmp fw FpLT rd rs1 rs2)
              | 2 => Some (I_FCmp fw FpEQ rd rs1 rs2)
              | _ => None
              end
          | 0x18 =>
              match decode_fp_int_fmt (bv_unsigned rs2) with
              | Some ifmt => Some (I_FCvtFToI fw ifmt rm rd rs1)
              | None => None
              end
          | 0x1A =>
              match decode_fp_int_fmt (bv_unsigned rs2) with
              | Some ifmt => Some (I_FCvtIToF fw ifmt rm rd rs1)
              | None => None
              end
          | 0x1C =>
              if bool_decide (bv_unsigned rs2 = 0) then
                match funct3 with
                | 0 => Some (I_FMvFToX fw rd rs1)
                | 1 => Some (I_FClass fw rd rs1)
                | _ => None
                end
              else None
          | 0x1E =>
              if bool_decide (bv_unsigned rs2 = 0 /\ funct3 = 0) then
                Some (I_FMvXToF fw rd rs1)
              else None
          | _ => None
          end
      end
  (* SYSTEM: Zicsr + Privileged *)
  | 0x73 =>
      let csr := bv_extract 20 12 w in
      match funct3 with
      | 0 =>
          if bool_decide (bv_unsigned rd = 0 /\ bv_unsigned rs1 = 0) then
            match bv_unsigned csr with
            | 0x000 => Some I_ECall
            | 0x001 => Some I_EBreak
            | 0x102 => Some I_SRet
            | 0x302 => Some I_MRet
            | 0x105 => Some I_WFI
            | _ =>
                if bool_decide (funct7 = 0x09) then Some (I_SFenceVMA rs1 rs2)
                else None
            end
          else if bool_decide (bv_unsigned rd = 0 /\ funct7 = 0x09) then
            Some (I_SFenceVMA rs1 rs2)
          else None
      | 1 => Some (I_CSRReg CsrRW rd rs1 csr)
      | 2 => Some (I_CSRReg CsrRS rd rs1 csr)
      | 3 => Some (I_CSRReg CsrRC rd rs1 csr)
      | 5 => Some (I_CSRImm CsrRW rd rs1 csr)
      | 6 => Some (I_CSRImm CsrRS rd rs1 csr)
      | 7 => Some (I_CSRImm CsrRC rd rs1 csr)
      | _ => None
      end
  | _ => None
  end.

(** ** 16-bit Compressed Instruction Decoder (Zca + Zcd for RV64) *)

Definition rvc_reg (r3 : bv 3) : reg_id :=
  Z_to_bv 5 (8 + bv_unsigned r3).

Definition rvc_x0 : reg_id := Z_to_bv 5 0.
Definition rvc_x1 : reg_id := Z_to_bv 5 1.
Definition rvc_x2 : reg_id := Z_to_bv 5 2.

Definition decode16 (h : word16) : option Instr :=
  let op     := bv_unsigned (bv_extract 0 2 h) in
  let funct3 := bv_unsigned (bv_extract 13 3 h) in
  let rd_p   := rvc_reg (bv_extract 2 3 h) in
  let rs1_p  := rvc_reg (bv_extract 7 3 h) in
  let rs2_p  := rvc_reg (bv_extract 2 3 h) in
  let rd_f   := bv_extract 7 5 h in
  let rs2_f  := bv_extract 2 5 h in
  match op with
  (* Quadrant 00 *)
  | 0 =>
      match funct3 with
      (* C.ADDI4SPN *)
      | 0 =>
          let nzuimm :=
            bv_concat 10 (bv_extract 7 4 h)
              (bv_concat 6 (bv_extract 11 2 h)
                (bv_concat 4 (bv_extract 5 1 h)
                  (bv_concat 3 (bv_extract 6 1 h) (Z_to_bv 2 0))))
          in
          if bool_decide (bv_unsigned nzuimm = 0) then None
          else Some (I_OpImm AluADD rd_p rvc_x2 (zext64 nzuimm))
      (* C.FLD (Zcd) *)
      | 1 =>
          let uimm :=
            bv_concat 8 (bv_extract 5 2 h)
              (bv_concat 6 (bv_extract 10 3 h) (Z_to_bv 3 0))
          in
          Some (I_FLoad Fp64 rd_p rs1_p (zext64 uimm))
      (* C.LW *)
      | 2 =>
          let uimm :=
            bv_concat 7 (bv_extract 5 1 h)
              (bv_concat 6 (bv_extract 10 3 h)
                (bv_concat 3 (bv_extract 6 1 h) (Z_to_bv 2 0)))
          in
          Some (I_Load W4 true rd_p rs1_p (zext64 uimm))
      (* C.LD (RV64) *)
      | 3 =>
          let uimm :=
            bv_concat 8 (bv_extract 5 2 h)
              (bv_concat 6 (bv_extract 10 3 h) (Z_to_bv 3 0))
          in
          Some (I_Load W8 true rd_p rs1_p (zext64 uimm))
      (* C.FSD (Zcd) *)
      | 5 =>
          let uimm :=
            bv_concat 8 (bv_extract 5 2 h)
              (bv_concat 6 (bv_extract 10 3 h) (Z_to_bv 3 0))
          in
          Some (I_FStore Fp64 rs1_p rs2_p (zext64 uimm))
      (* C.SW *)
      | 6 =>
          let uimm :=
            bv_concat 7 (bv_extract 5 1 h)
              (bv_concat 6 (bv_extract 10 3 h)
                (bv_concat 3 (bv_extract 6 1 h) (Z_to_bv 2 0)))
          in
          Some (I_Store W4 rs1_p rs2_p (zext64 uimm))
      (* C.SD (RV64) *)
      | 7 =>
          let uimm :=
            bv_concat 8 (bv_extract 5 2 h)
              (bv_concat 6 (bv_extract 10 3 h) (Z_to_bv 3 0))
          in
          Some (I_Store W8 rs1_p rs2_p (zext64 uimm))
      | _ => None
      end

  (* Quadrant 01 *)
  | 1 =>
      let ci_imm6 := bv_concat 6 (bv_extract 12 1 h) (bv_extract 2 5 h) in
      match funct3 with
      (* C.NOP / C.ADDI *)
      | 0 => Some (I_OpImm AluADD rd_f rd_f (sext64 ci_imm6))
      (* C.ADDIW (RV64) *)
      | 1 =>
          if bool_decide (bv_unsigned rd_f = 0) then None
          else Some (I_OpImm32 Alu32ADD rd_f rd_f (sext64 ci_imm6))
      (* C.LI *)
      | 2 => Some (I_OpImm AluADD rd_f rvc_x0 (sext64 ci_imm6))
      (* C.ADDI16SP / C.LUI *)
      | 3 =>
          if bool_decide (bv_unsigned rd_f = 2) then
            let nzimm :=
              bv_concat 10 (bv_extract 12 1 h)
                (bv_concat 9 (bv_extract 3 2 h)
                  (bv_concat 7 (bv_extract 5 1 h)
                    (bv_concat 6 (bv_extract 2 1 h)
                      (bv_concat 5 (bv_extract 6 1 h) (Z_to_bv 4 0)))))
            in
            if bool_decide (bv_unsigned nzimm = 0) then None
            else Some (I_OpImm AluADD rvc_x2 rvc_x2 (sext64 nzimm))
          else
            let nzimm := bv_concat 18 ci_imm6 (Z_to_bv 12 0) in
            if bool_decide (bv_unsigned ci_imm6 = 0) then None
            else Some (I_LUI rd_f (sext64 nzimm))
      (* C.SRLI / C.SRAI / C.ANDI / C.SUB / C.XOR / C.OR / C.AND / C.SUBW / C.ADDW *)
      | 4 =>
          let sub_op := bv_unsigned (bv_extract 10 2 h) in
          match sub_op with
          | 0 => Some (I_OpImm AluSRL rs1_p rs1_p (zext64 ci_imm6))
          | 1 => Some (I_OpImm AluSRA rs1_p rs1_p (zext64 ci_imm6))
          | 2 => Some (I_OpImm AluAND rs1_p rs1_p (sext64 ci_imm6))
          | 3 =>
              let b12 := bv_bit h 12 in
              let f2  := bv_unsigned (bv_extract 5 2 h) in
              match b12, f2 with
              | false, 0 => Some (I_Op AluSUB rs1_p rs1_p rs2_p)
              | false, 1 => Some (I_Op AluXOR rs1_p rs1_p rs2_p)
              | false, 2 => Some (I_Op AluOR  rs1_p rs1_p rs2_p)
              | false, 3 => Some (I_Op AluAND rs1_p rs1_p rs2_p)
              | true,  0 => Some (I_Op32 Alu32SUB rs1_p rs1_p rs2_p)
              | true,  1 => Some (I_Op32 Alu32ADD rs1_p rs1_p rs2_p)
              | _, _ => None
              end
          | _ => None
          end
      (* C.J *)
      | 5 =>
          let imm :=
            bv_concat 12 (bv_extract 12 1 h)
              (bv_concat 11 (bv_extract 8 1 h)
                (bv_concat 10 (bv_extract 9 2 h)
                  (bv_concat 8 (bv_extract 6 1 h)
                    (bv_concat 7 (bv_extract 7 1 h)
                      (bv_concat 6 (bv_extract 2 1 h)
                        (bv_concat 5 (bv_extract 11 1 h)
                          (bv_concat 4 (bv_extract 3 3 h) (Z_to_bv 1 0))))))))
          in
          Some (I_JAL rvc_x0 (sext64 imm))
      (* C.BEQZ / C.BNEZ *)
      | 6 =>
          let imm :=
            bv_concat 9 (bv_extract 12 1 h)
              (bv_concat 8 (bv_extract 5 2 h)
                (bv_concat 6 (bv_extract 2 1 h)
                  (bv_concat 5 (bv_extract 10 2 h)
                    (bv_concat 3 (bv_extract 3 2 h) (Z_to_bv 1 0)))))
          in
          Some (I_Branch BrEQ rs1_p rvc_x0 (sext64 imm))
      | 7 =>
          let imm :=
            bv_concat 9 (bv_extract 12 1 h)
              (bv_concat 8 (bv_extract 5 2 h)
                (bv_concat 6 (bv_extract 2 1 h)
                  (bv_concat 5 (bv_extract 10 2 h)
                    (bv_concat 3 (bv_extract 3 2 h) (Z_to_bv 1 0)))))
          in
          Some (I_Branch BrNE rs1_p rvc_x0 (sext64 imm))
      | _ => None
      end

  (* Quadrant 10 *)
  | 2 =>
      let ci_imm6 := bv_concat 6 (bv_extract 12 1 h) (bv_extract 2 5 h) in
      match funct3 with
      (* C.SLLI *)
      | 0 => Some (I_OpImm AluSLL rd_f rd_f (zext64 ci_imm6))
      (* C.FLDSP (Zcd) *)
      | 1 =>
          let uimm :=
            bv_concat 9 (bv_extract 2 3 h)
              (bv_concat 6 (bv_extract 12 1 h)
                (bv_concat 5 (bv_extract 5 2 h) (Z_to_bv 3 0)))
          in
          Some (I_FLoad Fp64 rd_f rvc_x2 (zext64 uimm))
      (* C.LWSP *)
      | 2 =>
          if bool_decide (bv_unsigned rd_f = 0) then None
          else
            let uimm :=
              bv_concat 8 (bv_extract 2 2 h)
                (bv_concat 6 (bv_extract 12 1 h)
                  (bv_concat 5 (bv_extract 4 3 h) (Z_to_bv 2 0)))
            in
            Some (I_Load W4 true rd_f rvc_x2 (zext64 uimm))
      (* C.LDSP (RV64) *)
      | 3 =>
          if bool_decide (bv_unsigned rd_f = 0) then None
          else
            let uimm :=
              bv_concat 9 (bv_extract 2 3 h)
                (bv_concat 6 (bv_extract 12 1 h)
                  (bv_concat 5 (bv_extract 5 2 h) (Z_to_bv 3 0)))
            in
            Some (I_Load W8 true rd_f rvc_x2 (zext64 uimm))
      (* C.JR / C.MV / C.EBREAK / C.JALR / C.ADD *)
      | 4 =>
          let b12 := bv_bit h 12 in
          if negb b12 then
            if bool_decide (bv_unsigned rs2_f = 0) then
              if bool_decide (bv_unsigned rd_f = 0) then None
              else Some (I_JALR rvc_x0 rd_f (Z_to_bv 64 0))
            else
              Some (I_Op AluADD rd_f rvc_x0 rs2_f)
          else
            if bool_decide (bv_unsigned rs2_f = 0) then
              if bool_decide (bv_unsigned rd_f = 0) then Some I_EBreak
              else Some (I_JALR rvc_x1 rd_f (Z_to_bv 64 0))
            else
              Some (I_Op AluADD rd_f rd_f rs2_f)
      (* C.FSDSP (Zcd) *)
      | 5 =>
          let uimm :=
            bv_concat 9 (bv_extract 7 3 h)
              (bv_concat 6 (bv_extract 10 3 h) (Z_to_bv 3 0))
          in
          Some (I_FStore Fp64 rvc_x2 rs2_f (zext64 uimm))
      (* C.SWSP *)
      | 6 =>
          let uimm :=
            bv_concat 8 (bv_extract 7 2 h)
              (bv_concat 6 (bv_extract 9 4 h) (Z_to_bv 2 0))
          in
          Some (I_Store W4 rvc_x2 rs2_f (zext64 uimm))
      (* C.SDSP (RV64) *)
      | 7 =>
          let uimm :=
            bv_concat 9 (bv_extract 7 3 h)
              (bv_concat 6 (bv_extract 10 3 h) (Z_to_bv 3 0))
          in
          Some (I_Store W8 rvc_x2 rs2_f (zext64 uimm))
      | _ => None
      end
  | _ => None
  end.

Definition is_compressed (h : word16) : bool :=
  negb (bool_decide (bv_unsigned (bv_extract 0 2 h) = 3)).

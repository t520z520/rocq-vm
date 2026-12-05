From Stdlib Require Import ZArith List Bool.
From stdpp Require Import base numbers bitvector.definitions bitvector.tactics countable fin.

Open Scope Z_scope.

(** * Fundamental Architectural Types for RVA20S64 + Ztso *)

Definition xlen : N := 64%N.
Definition physaddr_bits : N := 56%N.
Definition asid_bits : N := 16%N.

(** 64-bit architectural words, virtual addresses, and physical addresses.
    Physical addresses are stored as [bv 64] with a 56-bit validity predicate
    matching [config/rocq-hart.json] ([physaddr_bits = 56]). *)
Definition word64 := bv 64.
Definition word32 := bv 32.
Definition word16 := bv 16.
Definition byte   := bv 8.
Definition vaddr  := bv 64.
Definition paddr  := bv 64.
Definition reg_id := bv 5.
Definition freg_id := bv 5.
Definition csr_addr := bv 12.
Definition asid_t := bv 16.

Definition paddr_valid (a : paddr) : bool :=
  bool_decide (bv_unsigned a < 2 ^ Z.of_N physaddr_bits).

(** Privilege modes: U (0), S (1), M (3). *)
Inductive PrivilegeMode : Type :=
| PrivU
| PrivS
| PrivM.

Global Instance PrivilegeMode_eq_dec : EqDecision PrivilegeMode.
Proof. solve_decision. Defined.

Definition priv_to_bv (p : PrivilegeMode) : bv 2 :=
  match p with
  | PrivU => Z_to_bv 2 0
  | PrivS => Z_to_bv 2 1
  | PrivM => Z_to_bv 2 3
  end.

Definition priv_of_bv (b : bv 2) : option PrivilegeMode :=
  match bv_unsigned b with
  | 0 => Some PrivU
  | 1 => Some PrivS
  | 3 => Some PrivM
  | _ => None
  end.

Definition priv_le (p1 p2 : PrivilegeMode) : bool :=
  match p1, p2 with
  | PrivU, _ => true
  | PrivS, PrivS | PrivS, PrivM => true
  | PrivM, PrivM => true
  | _, _ => false
  end.

(** Natural memory access widths. *)
Inductive AccessWidth : Type :=
| W1  (* 1 byte  *)
| W2  (* 2 bytes *)
| W4  (* 4 bytes *)
| W8. (* 8 bytes *)

Global Instance AccessWidth_eq_dec : EqDecision AccessWidth.
Proof. solve_decision. Defined.

Definition width_bytes (w : AccessWidth) : nat :=
  match w with
  | W1 => 1%nat
  | W2 => 2%nat
  | W4 => 4%nat
  | W8 => 8%nat
  end.

Definition width_bytes_Z (w : AccessWidth) : Z :=
  Z.of_nat (width_bytes w).

Definition is_aligned (a : bv 64) (w : AccessWidth) : bool :=
  bool_decide (bv_unsigned a `mod` width_bytes_Z w = 0).

(** Classification of memory reads for PMP/PMA/Sv39 checks. *)
Inductive AccessType : Type :=
| AccFetch
| AccLoad
| AccStore
| AccAMO.

Global Instance AccessType_eq_dec : EqDecision AccessType.
Proof. solve_decision. Defined.

Inductive ReadKind : Type :=
| RData
| RFetch
| RPTW.

Global Instance ReadKind_eq_dec : EqDecision ReadKind.
Proof. solve_decision. Defined.

(** Atomic Memory Operations (Zaamo). *)
Inductive AmoOp : Type :=
| AmoSwap
| AmoAdd
| AmoXor
| AmoAnd
| AmoOr
| AmoMin
| AmoMax
| AmoMinu
| AmoMaxu.

Global Instance AmoOp_eq_dec : EqDecision AmoOp.
Proof. solve_decision. Defined.

(** IEEE-754 / RISC-V rounding modes. *)
Inductive RoundingMode : Type :=
| RM_RNE (* 000: Round to Nearest, ties to Even *)
| RM_RTZ (* 001: Round towards Zero *)
| RM_RDN (* 010: Round Down (towards -inf) *)
| RM_RUP (* 011: Round Up (towards +inf) *)
| RM_RMM (* 100: Round to Nearest, ties to Max Magnitude *)
.

Global Instance RoundingMode_eq_dec : EqDecision RoundingMode.
Proof. solve_decision. Defined.

Definition rm_to_bv (rm : RoundingMode) : bv 3 :=
  match rm with
  | RM_RNE => Z_to_bv 3 0
  | RM_RTZ => Z_to_bv 3 1
  | RM_RDN => Z_to_bv 3 2
  | RM_RUP => Z_to_bv 3 3
  | RM_RMM => Z_to_bv 3 4
  end.

Definition rm_of_bv (b : bv 3) : option RoundingMode :=
  match bv_unsigned b with
  | 0 => Some RM_RNE
  | 1 => Some RM_RTZ
  | 2 => Some RM_RDN
  | 3 => Some RM_RUP
  | 4 => Some RM_RMM
  | _ => None
  end.

(** Synchronous exception causes (Privileged ISA 1.12). *)
Inductive Exception : Type :=
| ExcInstrAddrMisaligned  (* 0 *)
| ExcInstrAccessFault     (* 1 *)
| ExcIllegalInstr         (* 2 *)
| ExcBreakpoint           (* 3 *)
| ExcLoadAddrMisaligned   (* 4 *)
| ExcLoadAccessFault      (* 5 *)
| ExcStoreAddrMisaligned  (* 6 *)
| ExcStoreAccessFault     (* 7 *)
| ExcECallU               (* 8 *)
| ExcECallS               (* 9 *)
| ExcECallM               (* 11 *)
| ExcInstrPageFault       (* 12 *)
| ExcLoadPageFault        (* 13 *)
| ExcStorePageFault       (* 15 *)
.

Global Instance Exception_eq_dec : EqDecision Exception.
Proof. solve_decision. Defined.

Definition exception_code (e : Exception) : Z :=
  match e with
  | ExcInstrAddrMisaligned => 0
  | ExcInstrAccessFault    => 1
  | ExcIllegalInstr        => 2
  | ExcBreakpoint          => 3
  | ExcLoadAddrMisaligned  => 4
  | ExcLoadAccessFault     => 5
  | ExcStoreAddrMisaligned => 6
  | ExcStoreAccessFault    => 7
  | ExcECallU              => 8
  | ExcECallS              => 9
  | ExcECallM              => 11
  | ExcInstrPageFault      => 12
  | ExcLoadPageFault       => 13
  | ExcStorePageFault      => 15
  end.

(** Asynchronous interrupt causes (M/S standard interrupts). *)
Inductive Interrupt : Type :=
| IrqSSoftware (* 1 *)
| IrqMSoftware (* 3 *)
| IrqSTimer    (* 5 *)
| IrqMTimer    (* 7 *)
| IrqSExternal (* 9 *)
| IrqMExternal (* 11 *)
.

Global Instance Interrupt_eq_dec : EqDecision Interrupt.
Proof. solve_decision. Defined.

Definition interrupt_code (i : Interrupt) : Z :=
  match i with
  | IrqSSoftware => 1
  | IrqMSoftware => 3
  | IrqSTimer    => 5
  | IrqMTimer    => 7
  | IrqSExternal => 9
  | IrqMExternal => 11
  end.

(** External inputs sampled by a hart step. The established four interrupt
    lines are driven by CLINT and PLIC; [irq_ssip] is an optional additional
    platform SSIP source. The scheduler can separately request a bounded
    exit from WFI when no enabled interrupt is pending. *)
Record IrqLines : Type := BuildIrqLines {
  irq_msip : bool;
  irq_mtip : bool;
  irq_meip : bool;
  irq_seip : bool;
  irq_ssip : bool;  (* Optional platform supervisor-software interrupt. *)
  irq_exit_wfi : bool;
}.

Definition mkIrqLines (msip mtip meip seip : bool) : IrqLines :=
  BuildIrqLines msip mtip meip seip false false.

Definition with_wfi_exit (irqs : IrqLines) (exit_wait : bool) : IrqLines :=
  BuildIrqLines (irq_msip irqs) (irq_mtip irqs) (irq_meip irqs)
    (irq_seip irqs) (irq_ssip irqs) exit_wait.

Definition mkIrqLinesWithSSIP
    (msip mtip meip seip ssip : bool) : IrqLines :=
  BuildIrqLines msip mtip meip seip ssip false.

Definition empty_irq_lines : IrqLines :=
  mkIrqLines false false false false.

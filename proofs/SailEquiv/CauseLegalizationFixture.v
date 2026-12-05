(** Representative cause CSR legalizations in RocqVM and generated Sail. *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge.

Open Scope Z_scope.

Definition cause_word (code : Z) : word64 := Z_to_bv 64 code.
Definition irq_word (code : Z) : word64 :=
  Z_to_bv 64 (Z.lor (Z.shiftl 1 63) code).
Definition cause_old : word64 := Z_to_bv 64 85.

Example mcause_exception_13_supported :
  legalize_cause_rva20s64 cause_old (cause_word 13) false = cause_word 13.
Proof. vm_compute. reflexivity. Qed.

Example mcause_exception_10_hypervisor_cause_rejected :
  legalize_cause_rva20s64 cause_old (cause_word 10) false = cause_old.
Proof. vm_compute. reflexivity. Qed.

Example mcause_exception_11_supported :
  legalize_cause_rva20s64 cause_old (cause_word 11) false = cause_word 11.
Proof. vm_compute. reflexivity. Qed.

Example mcause_exception_15_supported :
  legalize_cause_rva20s64 cause_old (cause_word 15) false = cause_word 15.
Proof. vm_compute. reflexivity. Qed.

Example mcause_rejects_hardware_error_in_privileged_isa_1_12 :
  legalize_cause_rva20s64 cause_old (cause_word 19) false = cause_old.
Proof. vm_compute. reflexivity. Qed.

Example mcause_reserved_14_keeps_old :
  legalize_cause_rva20s64 cause_old (cause_word 14) false = cause_old.
Proof. vm_compute. reflexivity. Qed.

Example mcause_reserved_17_keeps_old :
  legalize_cause_rva20s64 cause_old (cause_word 17) false = cause_old.
Proof. vm_compute. reflexivity. Qed.

Example mcause_unsupported_double_trap_keeps_old :
  legalize_cause_rva20s64 cause_old (cause_word 16) false = cause_old.
Proof. vm_compute. reflexivity. Qed.

Example mcause_unsupported_software_check_keeps_old :
  legalize_cause_rva20s64 cause_old (cause_word 18) false = cause_old.
Proof. vm_compute. reflexivity. Qed.

Example mcause_unsupported_hypervisor_cause_keeps_old :
  legalize_cause_rva20s64 cause_old (cause_word 20) false = cause_old.
Proof. vm_compute. reflexivity. Qed.

Example mcause_supported_interrupt_11 :
  legalize_cause_rva20s64 cause_old (irq_word 11) false = irq_word 11.
Proof. vm_compute. reflexivity. Qed.

Example mcause_reserved_interrupt_14_keeps_old :
  legalize_cause_rva20s64 cause_old (irq_word 14) false = cause_old.
Proof. vm_compute. reflexivity. Qed.

Example mcause_unsupported_hypervisor_interrupt_2_keeps_old :
  legalize_cause_rva20s64 cause_old (irq_word 2) false = cause_old.
Proof. vm_compute. reflexivity. Qed.

Example mcause_platform_interrupt_keeps_old :
  legalize_cause_rva20s64 cause_old (irq_word 16) false = cause_old.
Proof. vm_compute. reflexivity. Qed.

Example mcause_nonzero_high_cause_bits_keep_old :
  legalize_cause_rva20s64 cause_old (cause_word (2 ^ 6 + 13)) false = cause_old.
Proof. vm_compute. reflexivity. Qed.

Example scause_exception_14_is_accepted :
  legalize_cause_rva20s64 cause_old (cause_word 14) true = cause_word 14.
Proof. vm_compute. reflexivity. Qed.

Example scause_exception_17_is_accepted :
  legalize_cause_rva20s64 cause_old (cause_word 17) true = cause_word 17.
Proof. vm_compute. reflexivity. Qed.

Example scause_code_above_31_uses_common_checks :
  legalize_cause_rva20s64 cause_old (cause_word 32) true = cause_old.
Proof. vm_compute. reflexivity. Qed.

(** Constant Sail reductions pin down representative accepts and rejects in
    the profile table. These are fixture-level cross-checks, not a universal
    bitvector proof of the handwritten table. *)
Example sail_mcause_reserved_14_keeps_old :
  Sail.legalize_cause cause_old (cause_word 14) false = ST.returnM cause_old.
Proof. vm_compute. reflexivity. Qed.

Example sail_mcause_reserved_17_keeps_old :
  Sail.legalize_cause cause_old (cause_word 17) false = ST.returnM cause_old.
Proof. vm_compute. reflexivity. Qed.

Example sail_mcause_unsupported_vs_envcall_keeps_old :
  Sail.legalize_cause cause_old (cause_word 10) false = ST.returnM cause_old.
Proof. vm_compute. reflexivity. Qed.

Example sail_mcause_m_envcall_is_accepted :
  Sail.legalize_cause cause_old (cause_word 11) false = ST.returnM (cause_word 11).
Proof. vm_compute. reflexivity. Qed.

Example sail_mcause_reserved_interrupt_14_keeps_old :
  Sail.legalize_cause cause_old (irq_word 14) false = ST.returnM cause_old.
Proof. vm_compute. reflexivity. Qed.

Example sail_mcause_m_external_interrupt_is_accepted :
  Sail.legalize_cause cause_old (irq_word 11) false = ST.returnM (irq_word 11).
Proof. vm_compute. reflexivity. Qed.

Example sail_mcause_platform_interrupt_keeps_old :
  Sail.legalize_cause cause_old (irq_word 16) false = ST.returnM cause_old.
Proof. vm_compute. reflexivity. Qed.

Example sail_scause_code_14_is_accepted :
  Sail.legalize_cause cause_old (cause_word 14) true = ST.returnM (cause_word 14).
Proof. vm_compute. reflexivity. Qed.

Example sail_scause_code_17_is_accepted :
  Sail.legalize_cause cause_old (cause_word 17) true = ST.returnM (cause_word 17).
Proof. vm_compute. reflexivity. Qed.

Example sail_scause_code_32_is_rejected_by_common_checks :
  Sail.legalize_cause cause_old (cause_word 32) true = ST.returnM cause_old.
Proof. vm_compute. reflexivity. Qed.

Example source_mcause_14_agrees_with_sail_fixture :
  legalize_cause_rva20s64 cause_old (cause_word 14) false =
  (cause_old : word64) /\
  Sail.legalize_cause cause_old (cause_word 14) false = ST.returnM cause_old.
Proof. vm_compute. auto. Qed.

Example source_scause_14_agrees_with_sail_fixture :
  legalize_cause_rva20s64 cause_old (cause_word 14) true = cause_word 14 /\
  Sail.legalize_cause cause_old (cause_word 14) true = ST.returnM (cause_word 14).
Proof. vm_compute. auto. Qed.

Local Definition encoded_cause (irq : bool) (n : nat) : word64 :=
  Z_to_bv 64 (Z.of_nat n + if irq then 2 ^ 63 else 0).

Lemma low_cause_legalizers_agree old irq supervisor n :
  (n < 64)%nat ->
  Sail.legalize_cause old (encoded_cause irq n) supervisor =
  ST.returnM (legalize_cause_rva20s64 old (encoded_cause irq n) supervisor).
Proof.
  intro Hn. destruct irq, supervisor.
  all: let rec check next remaining :=
    lazymatch remaining with
    | O => lia
    | S ?remaining' =>
      destruct (Nat.eq_dec n next) as [-> | ?];
        [ vm_compute; reflexivity
        | let next' := eval compute in (S next) in check next' remaining' ]
    end in check O 64%nat.
Qed.

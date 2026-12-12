(** Terminal machine ECALL projections after the concrete cold-reset compute
    fold.  The aligned-PC hypothesis identifies EPC legalization with the
    folded instruction address; the reset fold fixes the direct trap vector
    at zero. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart CSR FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerBranchComputePureLean.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessExactBoardResetBranchComputeFoldMtvec.
From RocqVMProofs.SailEquiv Require Import EcallEbreakEquiv.
From RocqVMProofs.SailEquiv Require Import TrapEquivEntry TrapEquivProjection.
Import ListNotations.

Section FoldEcallEndpoint.
Context `{FloatOps}.

Theorem scalar_reset_branch_compute_ecall_terminal ram steps tlb ic
    (Hpriv : hart_priv
      (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart) = PrivM)
    (Hhalf : is_aligned (hart_pc
      (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart)) W2 = true) :
  hart_pc (apply_trap (set_icache
      (set_tlb (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart) tlb) ic)
      false (exception_code (ecall_exception PrivM)) (Z_to_bv 64 0)) =
        Z_to_bv 64 0 /\
  csr_mepc (hart_csr (apply_trap (set_icache
      (set_tlb (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart) tlb) ic)
      false (exception_code (ecall_exception PrivM)) (Z_to_bv 64 0))) =
        hart_pc (fold_left (reset_branch_compute_next_hart ram) steps
          scalar_board_reset_hart) /\
  csr_mcause (hart_csr (apply_trap (set_icache
      (set_tlb (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart) tlb) ic)
      false (exception_code (ecall_exception PrivM)) (Z_to_bv 64 0))) =
        Z_to_bv 64 11 /\
  csr_mtval (hart_csr (apply_trap (set_icache
      (set_tlb (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart) tlb) ic)
      false (exception_code (ecall_exception PrivM)) (Z_to_bv 64 0))) =
        Z_to_bv 64 0.
Proof.
  set (h := fold_left (reset_branch_compute_next_hart ram) steps
    scalar_board_reset_hart).
  assert (Hepc : legalize_epc (hart_pc h) = hart_pc h).
  { apply scalar_board_legalize_epc_aligned_halfword. exact Hhalf. }
  pose proof (scalar_reset_branch_compute_fold_mtvec_zero ram steps) as Hmtvec.
  set (entry := set_icache (set_tlb h tlb) ic).
  assert (Hentrypriv : hart_priv entry = PrivM).
  { unfold entry. cbn. exact Hpriv. }
  assert (Hentrymtvec : csr_mtvec (hart_csr entry) = Z_to_bv 64 0).
  { unfold entry. cbn. exact Hmtvec. }
  change (hart_pc (apply_trap entry false (exception_code (ecall_exception PrivM))
      (Z_to_bv 64 0)) = Z_to_bv 64 0 /\
    csr_mepc (hart_csr (apply_trap entry false
      (exception_code (ecall_exception PrivM)) (Z_to_bv 64 0))) = hart_pc h /\
    csr_mcause (hart_csr (apply_trap entry false
      (exception_code (ecall_exception PrivM)) (Z_to_bv 64 0))) = Z_to_bv 64 11 /\
    csr_mtval (hart_csr (apply_trap entry false
      (exception_code (ecall_exception PrivM)) (Z_to_bv 64 0))) = Z_to_bv 64 0).
  rewrite TrapEquivEntry.apply_trap_machine_pc by exact Hentrypriv.
  rewrite Hentrymtvec.
  assert (Hpc : trap_vector_pc (Z_to_bv 64 0) false
      (exception_code (ecall_exception PrivM)) = Z_to_bv 64 0).
  { apply bv_eq. unfold trap_vector_pc. cbn.
    rewrite bv_and_unsigned, Z.land_0_l. reflexivity. }
  split; [exact Hpc|].
  split.
  - rewrite TrapEquivProjection.apply_trap_machine_mepc by exact Hentrypriv.
    exact Hepc.
  - split.
    + rewrite TrapEquivEntry.apply_trap_machine_mcause by exact Hentrypriv.
      unfold trap_cause_word.
      vm_compute. reflexivity.
    + rewrite TrapEquivProjection.apply_trap_machine_mtval by exact Hentrypriv.
      reflexivity.
Qed.

End FoldEcallEndpoint.

(** Concrete cold compute-to-EBREAK wrapper.  It instantiates the checked
    schedule suffix with the four independent concrete compute adapters; the
    result is definitionally the full prefix-plus-EBREAK schedule statement. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVMProofs.SailEquiv Require Import RamChunks.
From RocqVMProofs.SailEquiv Require Import BareFetch.
From RocqVMProofs.SailEquiv Require Import EcallEbreakEquiv_ActiveMacro.
From RocqVM.ISA Require Import Hart CSR FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetEbreakTypedSuffix.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardEbreakTypedRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetEbreakMatchedFetchProvider.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerBranchComputePureLean.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeRoundInterface.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeClosed.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeFoldStatus.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardReset32BitFetchDomain.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardMixedIntegerRamSchedule.
From RocqVMProofs.SailEquiv Require Import Sv39EquivPmpScan.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeScheduleAppend.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSailSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSailRelaxed.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
Import ListNotations.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetComputeEbreakSuffix.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeRoundDispatcher.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetRvcConcreteRoundAdapter.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetUpperConcreteRoundAdapter.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeBaseAluAdapter.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeBranchAdapter.
Open Scope Z_scope.

Lemma scalar_reset_half_aligned_pc_rem4_cases (pc : paddr) :
  is_aligned pc W2 = true ->
  Z.rem (bv_unsigned pc) 4 = 0 \/ Z.rem (bv_unsigned pc) 4 = 2.
Proof.
  intro Halign. unfold is_aligned in Halign.
  apply bool_decide_eq_true_1 in Halign. simpl in Halign.
  change (bv_unsigned pc mod 2 = 0) in Halign.
  assert (Hnonneg : 0 <= bv_unsigned pc) by apply bv_unsigned_in_range.
  assert (Hdecomp4 : bv_unsigned pc = 4 * (bv_unsigned pc / 4) + bv_unsigned pc mod 4).
  { pose proof (Z.div_mod (bv_unsigned pc) 4 ltac:(lia)) as Hd4. lia. }
  assert (Hdecomp2 : bv_unsigned pc = 2 * (bv_unsigned pc / 2)).
  { pose proof (Z.div_mod (bv_unsigned pc) 2 ltac:(lia)) as Hd2.
    rewrite Halign in Hd2. lia. }
  assert (Hbound : 0 <= bv_unsigned pc mod 4 < 4) by
    (apply Z.mod_pos_bound; lia).
  assert (Hcases : bv_unsigned pc mod 4 = 0 \/ bv_unsigned pc mod 4 = 2) by nia.
  destruct Hcases as [H0|H2]; [left|right];
    rewrite Z.rem_mod_nonneg by lia; assumption.
Qed.

Definition scalar_exact_board_reset_concrete_compute_then_ebreak_schedule
    `{FO : FloatOps} (ram : RamState) (disk : gmap Z byte) (sectors : Z)
    (steps : list reset_branch_compute_step)
    (Hcert : reset_branch_compute_encoding_certificate
      ram scalar_board_reset_hart steps)
    (Hhead : forall h,
      h = fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart ->
      scalar_exact_board_reset_ebreak_fetch_head
        (sys_ram (scalar_board_reset_sys 0x80000000 ram disk sectors))
        (csr_pmp (hart_csr h)) (hart_pc h)) :=
  scalar_exact_board_reset_compute_then_ebreak_schedule
    ram disk sectors steps
    (scalar_exact_board_reset_branch_compute_round_dispatcher
      ram disk sectors
      (scalar_exact_board_reset_rvc_concrete_round_at ram disk sectors)
      (scalar_exact_board_reset_upper_concrete_round_at ram disk sectors)
      (scalar_exact_board_reset_basealu_forward_round_at ram disk sectors)
      (scalar_exact_board_reset_branch_compute_branch_round_at ram disk sectors))
    Hcert Hhead.

(** A four-byte RAM bound and halfword-aligned final PC suffice to construct
    the EBREAK fetch-head guard.  PMP fetch permissions are transported from
    the reset hart through the pure compute/branch fold. *)
Theorem scalar_exact_board_reset_ebreak_head_from_compute_fold
    `{FO : FloatOps} (ram : RamState) (disk : gmap Z byte) (sectors : Z)
    (steps : list reset_branch_compute_step) (h : HartState) :
  h = fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart ->
  ram_word32 ram (hart_pc h) = sync_instruction_word MachineEbreak ->
  0x80000000 <= bv_unsigned (hart_pc h) ->
  bv_unsigned (hart_pc h) + 4 <= 0x100000000 ->
  is_aligned (hart_pc h) W2 = true ->
  scalar_exact_board_reset_ebreak_fetch_head
    (sys_ram (scalar_board_reset_sys 0x80000000 ram disk sectors))
    (csr_pmp (hart_csr h)) (hart_pc h).
Proof.
  intros Hfold Hword Hbase Hbound Hhalf.
  pose proof (scalar_reset_half_aligned_pc_rem4_cases (hart_pc h) Hhalf) as Hres.
  pose proof (reset_branch_compute_fold_mie_pmp ram steps
    scalar_board_reset_hart) as (_ & Hpmp_fold).
  assert (Hpmp : csr_pmp (hart_csr h) =
      csr_pmp (hart_csr scalar_board_reset_hart)).
  { rewrite Hfold. exact Hpmp_fold. }
  pose proof (scalar_exact_board_reset_32bit_fetch_domain (hart_pc h)
    Hbase Hbound) as (Hrange4 & Hrange2 & Hrange2hi & Hpmp4 & Hpmp2 & Hpmp2hi).
  assert (Hram : sys_ram
      (scalar_board_reset_sys 0x80000000 ram disk sectors) = ram) by reflexivity.
  unfold scalar_exact_board_reset_ebreak_fetch_head.
  rewrite Hram.
  split; [exact Hword|].
  destruct Hres as [Hrem|Hrem].
  - left. split; [exact Hrem|]. split; [exact Hrange4|].
    now rewrite Hpmp.
  - right. repeat split; try assumption; now rewrite Hpmp.
Qed.

(** Convenient closed wrapper when the caller has the final RAM word and its
    fetch geometry, rather than a preassembled EBREAK head predicate. *)
Definition scalar_exact_board_reset_concrete_compute_then_ebreak_from_final_word
    `{FO : FloatOps} (ram : RamState) (disk : gmap Z byte) (sectors : Z)
    (steps : list reset_branch_compute_step)
    (Hcert : reset_branch_compute_encoding_certificate
      ram scalar_board_reset_hart steps)
    (Hword : ram_word32 ram
      (hart_pc (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart)) = sync_instruction_word MachineEbreak)
    (Hbase : 0x80000000 <= bv_unsigned
      (hart_pc (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart)))
    (Hbound : bv_unsigned
      (hart_pc (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart)) + 4 <= 0x100000000)
    (Hhalf : is_aligned
      (hart_pc (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart)) W2 = true) :=
  scalar_exact_board_reset_concrete_compute_then_ebreak_schedule
    ram disk sectors steps Hcert
    (ltac:(intros h Hfold; subst h;
      eapply scalar_exact_board_reset_ebreak_head_from_compute_fold;
      [reflexivity|exact Hword|exact Hbase|exact Hbound|exact Hhalf])).

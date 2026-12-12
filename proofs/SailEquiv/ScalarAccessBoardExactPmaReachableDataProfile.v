(** * Reachable exact-PMA data and trap-vector profile *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode Sv39 FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge ActualResetRHart
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardReachableProfile BoardCurrentPcAlignment
  BoardTrapVectorModes BoardMstatusGvaPreservation BoardMstatusSdPreservation
  ScalarMstatusModePreservation ScalarPagingProfilePreservation
  SatpModePreservation Sv39EquivPmpScan BoardEnvcfgPmmPreservation
  ScalarAccessPointerMask.
Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_pc_half_alignment_of_bit0_clear (pc : vaddr) :
  bv_bit pc 0 = false -> is_aligned pc W2 = true.
Proof.
  intro Hbit. unfold is_aligned. apply bool_decide_true.
  change (bv_unsigned pc mod 2 = 0).
  change (Z.testbit (bv_unsigned pc) 0 = false) in Hbit.
  rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 1 0) in Hbit by lia.
  change (Z.testbit (bv_unsigned pc mod 2) 0 = false) in Hbit.
  pose proof (Z.mod_pos_bound (bv_unsigned pc) 2 ltac:(lia)) as Hr.
  assert (Hcases : bv_unsigned pc mod 2 = 0 \/ bv_unsigned pc mod 2 = 1) by lia.
  destruct Hcases as [Hzero|Hone]; [exact Hzero|].
  now rewrite Hone in Hbit.
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.

Theorem scalar_exact_board_reachable_data_profile `{FloatOps}
    initial_ram disk sectors sys h s :
  let cs := hart_csr h in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_scalar_paging_profile h /\
  hart_satp_mode_legal h /\
  scalar_mstatus_mode_legal (csr_mstatus cs) /\
  sv39_pmp_addresses_legal (csr_pmp cs) /\
  is_aligned (hart_pc h) W2 = true /\
  legalize_epc (hart_pc h) = hart_pc h /\
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs /\
  (bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
  (forall cause,
    let vec := if (negb (bool_decide (hart_priv h = PrivM)) &&
                     bv_bit (csr_medeleg cs) (Z.to_N cause))%bool
               then csr_stvec cs else csr_mtvec cs in
    bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) /\
  (forall eff, (eff = PrivM -> scalar_pmm_disabled s PrivM) -> scalar_pmm_disabled s eff).
Proof.
  intros cs Hreach Hboundary.
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hlookup.
  unfold scalar_board_reset_sys in Hreach.
  destruct (reachable_scalar_board_hart_profile 0x80000000 ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys h Hreach Hlookup) as (_ & Hpaging & Hsatp & Hstatus & Hlegal).
  destruct (reachable_board_current_pc_bit0_clear board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys eq_refl Hreach) as [_ Hpc].
  pose proof (scalar_pc_half_alignment_of_bit0_clear (hart_pc h) (Hpc 0%nat h Hlookup)) as Haligned.
  pose proof (reachable_board_current_pc_legal board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys 0%nat h eq_refl Hreach Hlookup) as Hepc.
  pose proof (reachable_system_mstatus_sd_synced board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hsd.
  pose proof (reachable_board_hart_gva_clear board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hgva.
  destruct (reachable_system_trap_vector_modes_supported board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as [HMvec HSvec].
  pose proof (reachable_board_hart_envcfg_pmm_clear board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Henvcfg.
  destruct (sail_envcfg_pmm_disabled_from_hart h s
    (scalar_exact_boundary_hart _ _ _ _ Hboundary) Henvcfg) as [Hpmm_s Hpmm_u].
  split; [exact Hpaging|]. split; [exact Hsatp|]. split; [exact Hstatus|].
  split; [exact Hlegal|]. split; [exact Haligned|]. split; [exact Hepc|].
  split; [exact Hsd|]. split; [exact (conj (proj1 Hstatus) Hgva)|]. split.
  - intros cause.
    destruct (_ && _); [now apply stvec_mode_supported_values | now apply mtvec_mode_supported_values].
  - intros eff Hpmm_m.
    destruct eff; [exact Hpmm_u | exact Hpmm_s | exact (Hpmm_m eq_refl)].
Qed.

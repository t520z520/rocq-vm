(** * Fetch preconditions at exact cold reset for an aligned base instruction *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaBoundary ScalarPagingProfilePreservation
  SatpModePreservation Sv39EquivPmpScan ScalarAccessPaging.
From RocqVMProofs.SailEquiv Require Import BareFetch ClockBridge IrqEquivUpdateFull
  PmpAddressPreservation ScalarAccessBoardControls SailIrqUpdate PCBridge
  ScalarAccessBoardExactPmaTranslationReflect PmpEquiv.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_aligned_fetch_domain ram disk sectors
    (Hnoncompressed : Sail.isRVC (@subrange_vec_dec 32
      (ram_word32 ram (hart_pc scalar_board_reset_hart)) 15 0) = ST.returnM false) :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  0 < 0x80000000 <= 0x80000000 /\
  R_pmp (hart_csr h) sampled /\
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) /\
  scalar_paging_registers (hart_csr h) PrivM sampled /\
  translation_active (hart_csr h) PrivM = false /\
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) sampled =
    scalar_exact_board_pma_regions 0x80000000 /\
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) sampled = None /\
  Z.rem (bv_unsigned (sail_pc sampled)) 4 = 0 /\
  Sail.isRVC (@subrange_vec_dec 32 (ram_word32 ram (sail_pc sampled)) 15 0) =
    ST.returnM false /\
  range_contains 0x80000000 0x80000000 (sail_pc sampled) W4 = true /\
  pmp_check (csr_pmp (hart_csr h)) PrivM (sail_pc sampled) W4 AccFetch = true.
Proof.
  intros sys h s sampled.
  assert (Hsize : 4 <= 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors
    Hsize) as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s 0 false
    Hboundary) as (_ & _ & _ & Hsample & _ & Hcontrols & _ & _).
  assert (Hpc : sail_pc sampled = hart_pc h) by exact (R_hart_pc h sampled Hsample).
  assert (Hpaging_profile : hart_scalar_paging_profile h)
    by apply reset_hart_scalar_paging_profile.
  assert (Hsatp : hart_satp_mode_legal h) by apply reset_hart_satp_mode_legal.
  pose proof (scalar_paging_registers_from_hart h sampled (hart_priv h)
    Hsample Hpaging_profile Hsatp) as Hpaging.
  assert (Hlegal : sv39_pmp_addresses_legal (csr_pmp (hart_csr h)))
    by apply reset_hart_pmp_addresses_legal.
  assert (Hbare : translation_active (hart_csr h) PrivM = false) by reflexivity.
  assert (Htable : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) sampled =
      scalar_exact_board_pma_regions 0x80000000).
  { exact (scalar_exact_board_sv39_pma _ _ Hcontrols). }
  assert (Hhtif : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base)
      sampled = None).
  { exact (scalar_exact_board_sv39_htif _ _ Hcontrols). }
  assert (Hrange : range_contains 0x80000000 0x80000000 (sail_pc sampled) W4 = true).
  { rewrite Hpc. exact (scalar_board_reset_pc_in_ram 0x80000000 Hsize). }
  assert (Hpmp : pmp_check (csr_pmp (hart_csr h)) PrivM (sail_pc sampled) W4 AccFetch = true).
  { rewrite Hpc. unfold h, scalar_board_reset_hart.
    rewrite pmp_check_all_off; [reflexivity | intros; reflexivity]. }
  assert (HpagingM : scalar_paging_registers (hart_csr h) PrivM sampled).
  { exact Hpaging. }
  assert (Halign : Z.rem (bv_unsigned (sail_pc sampled)) 4 = 0).
  { rewrite Hpc. exact scalar_board_reset_pc_aligned. }
  assert (Hbase : Sail.isRVC (@subrange_vec_dec 32 (ram_word32 ram (sail_pc sampled)) 15 0)
      = ST.returnM false).
  { rewrite Hpc. exact Hnoncompressed. }
  split; [lia|].
  exact (conj (R_hart_pmp h sampled Hsample)
    (conj Hlegal (conj HpagingM (conj Hbare (conj Htable (conj Hhtif
      (conj Halign (conj Hbase (conj Hrange Hpmp))))))))).
Qed.

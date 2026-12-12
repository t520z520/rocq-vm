(** * Slot 16 event safety for the actual aligned base fetch at exact cold reset *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism HartStateEquiv
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarPagingProfilePreservation SatpModePreservation ScalarAccessPaging
  ScalarAccessBareTranslationSlot16Trace ScalarAccessFetchSlot16Trace
  ScalarAccessPmpcfgFetchRegisterFrame ScalarAccessPmpSlot16Trace
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull BareFetch PCBridge
  ScalarAccessBoardExactPmaTranslationReflect MachineRegisterEquiv PmpEquiv SailPostlude.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetAlignedFetchDomain
  ScalarAccessExactBoardRamReadSlot16.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_aligned_fetch_safe_run
    ram disk sectors
    (Hnoncompressed : Sail.isRVC (@subrange_vec_dec 32
      (ram_word32 ram (hart_pc scalar_board_reset_hart)) 15 0) = ST.returnM false) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  exists tr,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (sampled, mem) (ST.F_Base (ram_word32 ram (hart_pc h))) (sampled, mem) tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros board sys h s mem sampled.
  destruct (scalar_exact_board_reset_aligned_fetch_domain ram disk sectors Hnoncompressed)
    as (Hsize & Hrel & Hlegal & Hprofile & Hbare & Htable & Hhtif & Halign & Hbase & Hrange & Hpmp).
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors
    ltac:(lia)) as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s 0 false
    Hboundary) as (_ & _ & _ & Hsample & _ & _ & _ & _).
  assert (Hsamplepriv : ST.register_lookup sail_priv_reg sampled = pmp_sail_priv PrivM).
  { exact (R_hart_privilege h sampled Hsample). }
  pose proof (R_hart_pc h sampled Hsample) as Hpc.
  assert (Hsource' : pma_check_access
      (board_to_platform_cfg board 0) (sail_pc sampled) W4 AccFetch false false <> None).
  { rewrite <- Hpc. change (pma_check_access
      (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
      (Z_to_bv 64 0x80000000) W4 AccFetch false false <> None).
    vm_compute. discriminate. }
  destruct (sail_scalar_translate_bare_slot16_safe_run board (hart_csr h) PrivM
    (sail_pc sampled) (ST.InstructionFetch tt) sampled mem Hprofile Hbare eq_refl)
    as (tx & Htx & Hsafe_tx).
  destruct (scalar_exact_board_ram_read4_slot16_safe_with_pma 0x80000000
    (hart_csr h) sampled (sys_rom sys) (sys_ram sys) (sail_pc sampled) PrivM
    Hsize Hrel Hlegal Halign Hrange Hsource' Hpmp Htable Hhtif)
    as (tm & Htm & Hsafe_tm).
  destruct (sail_scalar_fetch_bytes4_from_safe_read board mem (sail_pc sampled)
    (sail_pc sampled) sampled sampled sampled (ST.Physaddr (sail_pc sampled))
    ST.PBMT_PMA (ram_word32 (sys_ram sys) (sail_pc sampled)) tx tm
    (ltac:(rewrite Hsamplepriv; exact Htx)) (ltac:(rewrite Hsamplepriv; exact Htm))
    Hsafe_tx Hsafe_tm) as (tb & Htb & Hsafe_tb).
  rewrite Hpc.
  exact (sail_scalar_fetch_aligned_base_from_safe_bytes board mem sampled sampled
    (ram_word32 (sys_ram sys) (sail_pc sampled)) tb Halign Hbase Htb Hsafe_tb).
Qed.

Theorem scalar_exact_board_reset_aligned_fetch_trace_safe
    ram disk sectors
    (Hnoncompressed : Sail.isRVC (@subrange_vec_dec 32
      (ram_word32 ram (hart_pc scalar_board_reset_hart)) 15 0) = ST.returnM false) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  forall result final tr,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (sampled, mem) result final tr ->
    final = (sampled, mem) /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros board sys h s mem sampled result final tr Hfetch.
  destruct (scalar_exact_board_reset_aligned_fetch_safe_run ram disk sectors Hnoncompressed)
    as (expected & Hexpected & Hsafe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hfetch Hexpected)
    as (_ & -> & ->).
  split; [reflexivity | exact Hsafe].
Qed.

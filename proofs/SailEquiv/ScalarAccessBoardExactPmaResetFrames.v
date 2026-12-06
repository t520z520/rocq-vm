(** * Reset and register frames for the exact board PMA table *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge FenceEquiv HartStateEquiv
  SailMacro SailScalarPhysicalBus SailBoardInputs ClintEquiv_Profile SigEquiv
  SailIrqUpdate IrqEquivSourceMipBridge ScalarAccessUpdateMip ActualResetRHart LrScEquiv WfiBoundary
  Sv39EquivPtePma ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude
  ScalarAccessBoardInitialBare ScalarAccessBoardInitialBoundary ScalarAccessBoardBoundary
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockProfile ScalarAccessBoardReservationProfile
  ScalarAccessBoardSoftwareMip ScalarAccessBoardExactPma ScalarAccessBoardTraceRegisterFrame.

Open Scope Z_scope.

Lemma scalar_exact_board_reset_mhartid ram_size :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid)
    (scalar_configure_exact_board_pma ram_size (scalar_board_reset_sail_state ram_size)) = Z_to_bv 64 0.
Proof.
  rewrite scalar_configure_exact_board_pma_other by discriminate.
  unfold scalar_board_reset_sail_state, scalar_actual_reset_board_state.
  do 10 rewrite register_lookup_set_other by reflexivity.
  vm_compute. reflexivity.
Qed.

Theorem scalar_exact_board_pma_reset_frames ram_size ram disk sectors :
  4 <= ram_size <= 0x80000000 ->
  let board := sail_rva20s64_board_config ram_size in
  let sys := scalar_board_reset_sys ram_size ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma ram_size (scalar_board_reset_sail_state ram_size) in
  R_hart h s /\
  R_pte_pma_regions (board_to_platform_cfg board 0) s /\
  scalar_source_single_hart sys /\
  sys_harts sys !! 0%nat = Some h /\
  R_scalar_direct_translation_cache (hart_tlb h) s /\
  R_sail_board_devices sys s /\
  scalar_mip_software_frame (hart_csr h) s /\
  R_wfi_boundary h s /\
  R_sail_reservation (hart_reservation h) s /\
  scalar_board_clock_filters_clear s /\
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 /\
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size.
Proof.
  intros Hsize board sys h s.
  pose proof (proj1 (scalar_board_reset_starts_at_bare_boundary ram_size ram disk sectors Hsize))
    as Hboundary.
  destruct (scalar_exact_board_pma_reset ram_size Hsize) as [Hhart Hpte].
  assert (Hframe : forall r, r <> ST.R_list_PMA_Region ST.pma_regions ->
    ST.register_lookup r s = ST.register_lookup r (scalar_board_reset_sail_state ram_size)).
  { intros r Hother. exact (scalar_configure_exact_board_pma_other ram_size _ r Hother). }
  split; [exact Hhart|]. split; [exact Hpte|].
  split; [exact (scalar_boundary_single_hart _ _ _ Hboundary)|].
  split; [exact (scalar_boundary_hart0 _ _ _ Hboundary)|].
  split.
  { eapply (scalar_direct_cache_lookup_frame (hart_tlb h) (scalar_board_reset_sail_state ram_size));
      [apply Hframe; discriminate|exact (scalar_boundary_direct_cache _ _ _ Hboundary)]. }
  split.
  { destruct (scalar_boundary_devices_related _ _ _ Hboundary) as [[Hmsip Hcmp Htime] Hsignals].
    constructor.
    - constructor; rewrite Hframe by discriminate; assumption.
    - unfold R_sail_sig in *.
      rewrite (Hframe (ST.R_bitvector_1 ST.sig_msip)), (Hframe (ST.R_bitvector_1 ST.sig_meip)),
        (Hframe (ST.R_bitvector_1 ST.sig_seip)), (Hframe (ST.R_bitvector_1 ST.sig_ssip)) by discriminate.
      exact Hsignals. }
  split.
  { eapply scalar_software_mip_frame_congr with (cs := hart_csr h) (s := scalar_board_reset_sail_state ram_size).
    - reflexivity.
    - reflexivity.
    - exact (Hframe SailIrqUpdate.r_mip ltac:(discriminate)).
    - exact (scalar_boundary_software_mip _ _ _ Hboundary). }
  split; [apply R_wfi_boundary_active; exact (proj1 scalar_board_reset_hart_quiescent)|].
  split.
  { unfold R_sail_reservation. rewrite (Hframe sail_reservation_addr_reg) by discriminate.
    exact (scalar_board_reservation_at_reset ram_size). }
  split.
  { unfold scalar_board_clock_filters_clear.
    rewrite (Hframe (ST.R_bitvector_64 ST.mcyclecfg)), (Hframe (ST.R_bitvector_64 ST.minstretcfg)) by discriminate.
    apply scalar_board_reset_filter_registers_clear. }
  split; [exact (scalar_exact_board_reset_mhartid ram_size)|].
  exact (scalar_configure_exact_board_pma_table ram_size (scalar_board_reset_sail_state ram_size)).
Qed.

(** A generated macro that frames the PMA register carries the installed
    table to the next state, independently of the instruction's data route. *)
Theorem scalar_exact_board_pma_after_framed_macro ram_size step_no exit_wait tick
    s mem waiting s' mem' trace :
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  sail_macro_step (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
    step_no exit_wait tick s mem waiting s' mem' trace ->
  Forall (sail_event_preserves_register (ST.R_list_PMA_Region ST.pma_regions)) trace ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s' = scalar_exact_board_pma_regions ram_size.
Proof.
  unfold sail_macro_step. intros Htable Hrun Hframe.
  exact (eq_trans (sail_scalar_trace_preserves_register (sail_rva20s64_board_config ram_size)
    (ST.R_list_PMA_Region ST.pma_regions) _ _ _ _ _ _ Hrun Hframe) Htable).
Qed.

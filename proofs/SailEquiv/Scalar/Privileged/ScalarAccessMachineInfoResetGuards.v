(** ID CSR guards at the exact Sail board reset and across a framed macro. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  ScalarAccessBoardInitialBare ScalarAccessBoardInitialBoundary
  ScalarAccessBoardExactPma ScalarAccessMachineInfoRead ScalarAccessMarchidRead
  ScalarAccessBoardTraceRegisterFrame SailMacro SailScalarPhysicalBus MachineRegisterEquiv.

Open Scope Z_scope.

Local Definition info_board := sail_rva20s64_board_config 0x80000000.
Local Definition info_cfg := board_to_platform_cfg info_board 0.
Local Definition info_reset := scalar_configure_exact_board_pma 0x80000000
  (scalar_board_reset_sail_state 0x80000000).

Lemma scalar_board_reset_machine_info_guards :
  mvendorid_read_matches_config info_cfg info_reset /\
  ST.register_lookup marchid_read_reg info_reset = cfg_marchid info_cfg /\
  mimpid_read_matches_config info_cfg info_reset /\
  mconfigptr_read_matches_config info_reset.
Proof.
  unfold info_reset, scalar_configure_exact_board_pma.
  repeat rewrite register_lookup_set_other
    by (apply register_beq_false_of_neq; vm_compute; discriminate).
  unfold scalar_board_reset_sail_state, scalar_actual_reset_board_state.
  repeat rewrite register_lookup_set_other
    by (apply register_beq_false_of_neq; vm_compute; discriminate).
  unfold mvendorid_read_matches_config, mvendorid_read_value,
    marchid_read_reg, marchid_read_addr, mimpid_read_matches_config,
    mconfigptr_read_matches_config, info_cfg, info_board,
    mvendorid_read_reg, mimpid_read_reg, mconfigptr_read_reg.
  repeat split; apply bv_eq; vm_compute; reflexivity.
Qed.

Lemma scalar_board_machine_info_guards_preserved_by_macro step_no exit_wait tick
    s mem waiting s' mem' trace :
  mvendorid_read_matches_config info_cfg s ->
  ST.register_lookup marchid_read_reg s = cfg_marchid info_cfg ->
  mimpid_read_matches_config info_cfg s ->
  mconfigptr_read_matches_config s ->
  sail_macro_step (sail_scalar_physical_effects info_board)
    step_no exit_wait tick s mem waiting s' mem' trace ->
  Forall (sail_event_preserves_register mvendorid_read_reg) trace ->
  Forall (sail_event_preserves_register marchid_read_reg) trace ->
  Forall (sail_event_preserves_register mimpid_read_reg) trace ->
  Forall (sail_event_preserves_register mconfigptr_read_reg) trace ->
  mvendorid_read_matches_config info_cfg s' /\
  ST.register_lookup marchid_read_reg s' = cfg_marchid info_cfg /\
  mimpid_read_matches_config info_cfg s' /\
  mconfigptr_read_matches_config s'.
Proof.
  intros Hvendor Harch Himp Hptr Hrun Hvendor_frame Harch_frame Himp_frame Hptr_frame.
  unfold sail_macro_step in Hrun.
  pose proof (sail_scalar_trace_preserves_register info_board mvendorid_read_reg
    _ _ _ _ _ _ Hrun Hvendor_frame) as Hvendor_eq.
  pose proof (sail_scalar_trace_preserves_register info_board marchid_read_reg
    _ _ _ _ _ _ Hrun Harch_frame) as Harch_eq.
  pose proof (sail_scalar_trace_preserves_register info_board mimpid_read_reg
    _ _ _ _ _ _ Hrun Himp_frame) as Himp_eq.
  pose proof (sail_scalar_trace_preserves_register info_board mconfigptr_read_reg
    _ _ _ _ _ _ Hrun Hptr_frame) as Hptr_eq.
  cbn in Hvendor_eq, Harch_eq, Himp_eq, Hptr_eq.
  unfold mvendorid_read_matches_config, mvendorid_read_value,
    mimpid_read_matches_config, mconfigptr_read_matches_config in *.
  rewrite Hvendor_eq, Harch_eq, Himp_eq, Hptr_eq.
  repeat split; assumption.
Qed.

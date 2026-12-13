(** * Machine pointer masking at reset and across framed board rounds *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import MachineWord.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge FenceEquiv
  ActualResetRHart ScalarAccessBoardInitialBare ScalarAccessBoardInitialBoundary ScalarAccessBoardControls
  ScalarAccessBoardTranslationProfile ScalarAccessPointerMask
  ScalarAccessBoardTraceRegisterFrame SailMacro SailScalarPhysicalBus.

Open Scope Z_scope.

Lemma scalar_board_reset_machine_pmm_disabled ram_size :
  scalar_pmm_disabled (scalar_board_reset_sail_state ram_size) PrivM.
Proof.
  unfold scalar_pmm_disabled, scalar_board_reset_sail_state, scalar_actual_reset_board_state.
  do 10 rewrite register_lookup_set_other by reflexivity.
  change (Sail._get_Seccfg_PMM
    (ST.register_lookup (ST.R_bitvector_64 ST.mseccfg) ActualResetRHart.actual_reset_final) =
    MachineWord.N_to_word 2 0).
  vm_compute. reflexivity.
Qed.

Lemma scalar_board_machine_pmm_disabled_after_trace board step_no exit_wait tick
    s mem waiting s' mem' trace :
  scalar_pmm_disabled s PrivM ->
  sail_macro_step (sail_scalar_physical_effects board) step_no exit_wait tick s mem
    waiting s' mem' trace ->
  Forall (sail_event_preserves_register (ST.R_bitvector_64 ST.mseccfg)) trace ->
  scalar_pmm_disabled s' PrivM.
Proof.
  unfold scalar_pmm_disabled, sail_macro_step.
  intros Hdisabled Hrun Hframe.
  pose proof (sail_scalar_trace_preserves_register board (ST.R_bitvector_64 ST.mseccfg)
    _ _ _ _ _ _ Hrun Hframe) as Hlookup.
  cbn [fst] in Hlookup. rewrite Hlookup.
  exact Hdisabled.
Qed.

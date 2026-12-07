(** * Generated machine security configuration keeps its PMM field *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailRunBindInversion TrapEquivProjection FenceEquiv
  ScalarAccessBoardInitialBare ScalarAccessBoardInitialBoundary ScalarAccessPointerMask
  ScalarAccessBoardExactPma ScalarAccessBoardMachinePmm.

Import ListNotations.
Open Scope Z_scope.

Lemma sail_board_smmpm_disabled :
  Sail.currentlyEnabled ST.Ext_Smmpm = ST.returnM false.
Proof. reflexivity. Qed.

Local Lemma sail_mseccfg_update_keeps_pmm old mlpe sseed useed :
  Sail._get_Seccfg_PMM
    (Sail._update_Seccfg_USEED
      (Sail._update_Seccfg_SSEED
        (Sail._update_Seccfg_MLPE
          (Sail._update_Seccfg_PMM old (Sail._get_Seccfg_PMM old)) mlpe) sseed) useed) =
  Sail._get_Seccfg_PMM old.
Proof.
  unfold Sail._get_Seccfg_PMM, Sail._update_Seccfg_USEED, Sail._update_Seccfg_SSEED,
    Sail._update_Seccfg_MLPE, Sail._update_Seccfg_PMM, subrange_vec_dec, update_subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx, MachineWord.slice.
  rewrite !MachineWord.cast_idx_refl.
  rewrite (@extract_update_slice_other 64 _ 32 2 8 1 useed
    ltac:(lia) ltac:(lia) ltac:(right; lia)).
  rewrite (@extract_update_slice_other 64 _ 32 2 9 1 sseed
    ltac:(lia) ltac:(lia) ltac:(right; lia)).
  rewrite (@extract_update_slice_other 64 _ 32 2 10 1 mlpe
    ltac:(lia) ltac:(lia) ltac:(right; lia)).
  exact (@extract_update_slice_same 64 old 32 2 (bv_extract 32 2 old) ltac:(lia)).
Qed.

Theorem sail_board_legalize_mseccfg_preserves_pmm {S} (handle : effect_handler_on S)
    old requested start value final trace :
  sail_run handle (Sail.legalize_mseccfg old requested) start value final trace ->
  Sail._get_Seccfg_PMM value = Sail._get_Seccfg_PMM old.
Proof.
  intro Hrun. unfold Sail.legalize_mseccfg in Hrun.
  assert (Hlp : Sail.hartSupports ST.Ext_Zicfilp = ST.returnM false) by reflexivity.
  rewrite sail_board_smmpm_disabled, Hlp in Hrun.
  destruct (sail_run_bind_decompose handle _ _ _ _ _ _ Hrun)
    as (sseed_ro & after_sseed & tsseed & tail_sseed & _ & Hsseed & _).
  destruct (sail_run_bind_decompose handle _ _ _ _ _ _ Hsseed)
    as (useed_ro & after_useed & tuseed & tail_useed & _ & Huseed & _).
  set (written :=
    Sail._update_Seccfg_USEED
      (Sail._update_Seccfg_SSEED
        (Sail._update_Seccfg_MLPE
          (Sail._update_Seccfg_PMM old (Sail._get_Seccfg_PMM old))
          (MachineWord.N_to_word 1 0))
        (if sseed_ro then MachineWord.N_to_word 1 0 else Sail._get_Seccfg_SSEED requested))
      (if useed_ro then MachineWord.N_to_word 1 0 else Sail._get_Seccfg_USEED requested)).
  change (sail_run handle (ST.returnM written) after_useed value final tail_useed) in Huseed.
  assert (Hret : sail_run handle (ST.returnM written) after_useed written after_useed [])
    by constructor.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Huseed Hret) as (-> & _ & _).
  apply sail_mseccfg_update_keeps_pmm.
Qed.

Corollary scalar_exact_board_reset_machine_pmm_disabled ram_size :
  scalar_pmm_disabled
    (scalar_configure_exact_board_pma ram_size (scalar_board_reset_sail_state ram_size)) PrivM.
Proof.
  unfold scalar_configure_exact_board_pma, scalar_pmm_disabled.
  rewrite register_lookup_set_other by reflexivity.
  exact (scalar_board_reset_machine_pmm_disabled ram_size).
Qed.

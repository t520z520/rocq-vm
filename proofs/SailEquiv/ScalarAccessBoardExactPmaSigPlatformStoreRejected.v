(** * A SIG platform store with a reserved bit set faults without a state update *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface SailInterruptGenerator.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaSigPlatformStoreGuard.

Open Scope Z_scope.

Local Definition pa : paddr := scalar_board_sig_platform_write_pa_focused.

Local Definition rejected :=
  Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt) :
  Values.result bool (ST.physaddr * ST.ExceptionType).

Local Lemma scalar_sig_platform_slice (x : mword 64) :
  subrange_vec_dec x 30 0 = bv_extract 0 31 x.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl. unfold to_word_idx.
  rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Theorem scalar_sig_platform_rejected_word_runs (value : word32) sig s :
  sail_sig_platform_write sig (zext64 value) = None ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.mmio_write (ST.Physaddr pa) 4 value) s rejected s trace.
Proof.
  intro Hsource.
  assert (Hbad : Z.land (bv_unsigned (bv_extract 0 31 (zext64 value))) (Z.lnot 0xA0A) <> 0).
  { unfold sail_sig_platform_write in Hsource.
    destruct (_ =? 0) eqn:Hallow in Hsource; [discriminate |].
    exact (proj1 (Z.eqb_neq _ _) Hallow). }
  apply (proj2 (scalar_sig_platform_reserved_mask_rejects (zext64 value))) in Hbad.
  rewrite <- scalar_sig_platform_slice in Hbad.
  assert (Hclint : exists trace, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr pa) 4) s false s trace).
  { unfold pa, Sail.within_clint. eexists. eapply SailRunNext; [reflexivity|].
    cbn beta zeta. destruct (Z.geb (uint (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s)) 4095);
      constructor. }
  unfold Sail.mmio_write. eapply bind_exists; [exact Hclint |].
  change (exists trace, sail_run (with_registers reject_effects)
    (Sail.sig_store (ST.Physaddr pa) 4 value) s rejected s trace).
  assert (Hbody : Sail.sig_store (ST.Physaddr pa) 4 value = ST.returnM rejected).
  { unfold Sail.sig_store. cbv beta iota zeta.
    repeat lazymatch goal with
    | |- (if ?flag then _ else _) = _ =>
      first [replace flag with false by reflexivity | replace flag with true by reflexivity];
      cbv iota
    end.
    assert (Hzero : Sail.zeros' 31 = Z_to_bv 31 0) by (apply bv_eq; reflexivity).
    lazymatch goal with
    | |- (if ?flag then _ else _) = _ =>
      assert (Hguard : flag = true);
        [change (@neq_vec 31
          (subrange_vec_dec (scalar_sig_platform_clear_enables (zext64 value) : mword 64) 30 0)
          (Sail.zeros' 31) = true); now rewrite Hzero
        | now rewrite Hguard]
    end. }
  rewrite Hbody. apply return_runs.
Qed.

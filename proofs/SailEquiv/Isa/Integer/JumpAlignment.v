From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords MachineWord Values.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPostlude PCBridge ExecEquiv_Branch.

Open Scope Z_scope.

(* This export supports C and Zca. At runtime the misa.C bit controls
   whether the halfword-aligned branch of [jump_to] can succeed. *)
Definition sail_misa_c_enabled (s : ST.regstate) : Prop :=
  Sail._get_Misa_C (ST.register_lookup sail_misa_reg s) = Z_to_bv 1 1.

Lemma sail_zca_check_runs fallback s :
  sail_misa_c_enabled s ->
  exists tr, sail_run (with_registers fallback) (Sail.currentlyEnabled ST.Ext_Zca)
    s true s tr.
Proof.
  intro Hc.
  eexists. unfold Sail.currentlyEnabled.
  econstructor; [reflexivity |].
  cbn beta iota zeta.
  unfold sail_misa_c_enabled, sail_misa_reg in Hc.
  rewrite Hc. constructor.
Qed.

Theorem sail_halfword_jump_runs s target :
  @access_vec_dec 64 target 0 = Z_to_bv 1 0 ->
  sail_misa_c_enabled s ->
  exists tr, sail_run (with_registers reject_effects) (Sail.jump_to target)
    s Sail.RETIRE_SUCCESS (put_sail_nextpc s target) tr.
Proof.
  intros H0 Hc.
  destruct (@eq_vec 1 (@access_vec_dec 64 target 1) (Z_to_bv 1 0)) eqn:H1.
  - apply eq_vec_true_iff in H1.
    apply sail_aligned_jump_runs. split; assumption.
  - (* At bit 1 = 1, the instruction checks [misa.C] before setting nextPC. *)
    assert (Hone : @access_vec_dec 64 target 1 = Z_to_bv 1 1).
    { apply eq_vec_false_iff in H1. apply bv_eq.
      pose proof (bv_unsigned_in_range 1 (@access_vec_dec 64 target 1)) as Hr.
      change (0 <= bv_unsigned (@access_vec_dec 64 target 1) < 2) in Hr.
      destruct (Z.eq_dec (bv_unsigned (@access_vec_dec 64 target 1)) 0).
      - exfalso. apply H1. now apply bv_eq.
      - change (bv_unsigned (@access_vec_dec 64 target 1) = 1). lia. }
    destruct (sail_zca_check_runs reject_effects s Hc) as [tz Hz].
    unfold Sail.jump_to. rewrite H0, Hone.
    unfold Sail.ext_control_check_pc. cbn iota.
    rewrite mr_seq_return.
    lazymatch goal with
    | |- context [ST.Defs.assert_exp ?b ?msg] =>
      let Ha := fresh in
      assert (Ha : ST.Defs.assert_exp b msg = ST.returnM tt) by reflexivity;
      rewrite Ha
    end.
    rewrite mr_lift_return, mr_seq_return.
    replace (Sail.bit_to_bool (Z_to_bv 1 1)) with true by reflexivity.
    unfold ST.Defs.and_boolM.
    rewrite mr_bind_return.
    eexists.
    eapply run_lift_then_catch2; [intros; reflexivity | exact Hz |].
    cbn beta iota zeta. rewrite mr_bind_return.
    econstructor; [reflexivity | constructor].
Qed.

From Stdlib Require Import ZArith.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism XRegBridge.

Open Scope Z_scope.

Definition sail_boot_dtb : word64 := Z_to_bv 64 0x1000.

Local Definition boot_a0 : reg_id := Z_to_bv 5 10.
Local Definition boot_a1 : reg_id := Z_to_bv 5 11.
Local Definition boot_mhartid := ST.R_bitvector_64 ST.mhartid.

Definition sail_boot_args_regs (s : ST.regstate) : ST.regstate :=
  sail_xwrite (sail_xwrite s boot_a0 (ST.register_lookup boot_mhartid s))
    boot_a1 sail_boot_dtb.

Theorem sail_init_boot_requirements_runs s :
  exists tr, sail_run (with_registers reject_effects)
    (Sail.init_boot_requirements tt) s tt (sail_boot_args_regs s) tr.
Proof.
  eexists. do 3 (econstructor; [reflexivity |]). constructor.
Qed.

Lemma sail_boot_args_a0 s :
  sail_xread (sail_boot_args_regs s) boot_a0 = ST.register_lookup boot_mhartid s.
Proof.
  unfold sail_boot_args_regs.
  rewrite sail_xread_write_other by (intro H; discriminate (f_equal bv_unsigned H)).
  rewrite sail_xread_write_same. reflexivity.
Qed.

Lemma sail_boot_args_a1 s :
  sail_xread (sail_boot_args_regs s) boot_a1 = sail_boot_dtb.
Proof. unfold sail_boot_args_regs. rewrite sail_xread_write_same. reflexivity. Qed.

Lemma sail_boot_args_xread_other s r :
  r <> boot_a0 -> r <> boot_a1 ->
  sail_xread (sail_boot_args_regs s) r = sail_xread s r.
Proof. intros H0 H1. unfold sail_boot_args_regs. now rewrite !sail_xread_write_other. Qed.

Theorem init_hart_sail_boot_args_agree entry dtb hid s :
  ST.register_lookup boot_mhartid s = Z_to_bv 64 (Z.of_nat hid) ->
  (forall r, r <> boot_a0 -> r <> boot_a1 -> sail_xread s r = Z_to_bv 64 0) ->
  (R_xregs (init_hart_state entry dtb hid) (sail_boot_args_regs s) <->
    dtb = sail_boot_dtb).
Proof.
  intros Hhid Hzero. split.
  - intro Hregs. specialize (Hregs boot_a1).
    rewrite sail_boot_args_a1 in Hregs. exact Hregs.
  - intros -> r. destruct (decide (r = boot_a0)) as [->|H0].
    + rewrite sail_boot_args_a0, Hhid. reflexivity.
    + destruct (decide (r = boot_a1)) as [->|H1].
      * rewrite sail_boot_args_a1. reflexivity.
      * rewrite sail_boot_args_xread_other, Hzero by assumption.
        unfold read_xreg, init_hart_state. cbn [hart_xregs].
        assert (Hr0 : bv_unsigned r <> 10).
        { intros E. apply H0, bv_eq. exact E. }
        assert (Hr1 : bv_unsigned r <> 11).
        { intros E. apply H1, bv_eq. exact E. }
        rewrite (bool_decide_false (bv_unsigned r = 10) Hr0),
          (bool_decide_false (bv_unsigned r = 11) Hr1).
        destruct (bool_decide (bv_unsigned r = 0)); reflexivity.
Qed.

Corollary sail_init_boot_requirements_agrees entry dtb hid s :
  ST.register_lookup boot_mhartid s = Z_to_bv 64 (Z.of_nat hid) ->
  (forall r, r <> boot_a0 -> r <> boot_a1 -> sail_xread s r = Z_to_bv 64 0) ->
  dtb = sail_boot_dtb ->
  exists s' tr, sail_run (with_registers reject_effects)
    (Sail.init_boot_requirements tt) s tt s' tr /\
    R_xregs (init_hart_state entry dtb hid) s'.
Proof.
  intros Hhid Hzero Hdtb. destruct (sail_init_boot_requirements_runs s) as [tr Hrun].
  exists (sail_boot_args_regs s), tr. split; [exact Hrun|].
  now apply (proj2 (init_hart_sail_boot_args_agree entry dtb hid s Hhid Hzero)).
Qed.

Corollary sail_init_boot_requirements_dtb_necessary entry dtb hid s s' tr :
  sail_run (with_registers reject_effects)
    (Sail.init_boot_requirements tt) s tt s' tr ->
  R_xregs (init_hart_state entry dtb hid) s' ->
  dtb = sail_boot_dtb.
Proof.
  intros Hrun Hregs. destruct (sail_init_boot_requirements_runs s) as [tr' Hexact].
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexact) as [_ [-> _]].
  specialize (Hregs boot_a1). now rewrite sail_boot_args_a1 in Hregs.
Qed.

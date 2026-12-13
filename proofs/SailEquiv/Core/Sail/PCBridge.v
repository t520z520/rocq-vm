From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge.

Import ListNotations.
Open Scope Z_scope.

Definition sail_pc_reg : ST.register := ST.R_bitvector_64 ST.PC.
Definition sail_nextpc_reg : ST.register := ST.R_bitvector_64 ST.nextPC.
Definition sail_pc (s : ST.regstate) : word64 := ST.register_lookup sail_pc_reg s.
Definition sail_nextpc (s : ST.regstate) : word64 := ST.register_lookup sail_nextpc_reg s.
Definition put_sail_pc (s : ST.regstate) (v : word64) := ST.register_set sail_pc_reg v s.
Definition put_sail_nextpc (s : ST.regstate) (v : word64) := ST.register_set sail_nextpc_reg v s.

Definition R_pc (h : HartState) (s : ST.regstate) := hart_pc h = sail_pc s.

Lemma sail_pc_put_nextpc s v : sail_pc (put_sail_nextpc s v) = sail_pc s.
Proof.
  exact (register_lookup_set_other sail_nextpc_reg sail_pc_reg v s eq_refl).
Qed.

Lemma sail_nextpc_put_nextpc s v : sail_nextpc (put_sail_nextpc s v) = v.
Proof. exact (register_lookup_set_same sail_nextpc_reg v s). Qed.

Lemma sail_pc_put_pc s v : sail_pc (put_sail_pc s v) = v.
Proof. exact (register_lookup_set_same sail_pc_reg v s). Qed.

Lemma xwrite_preserves_sail_pc s r v : sail_pc (sail_xwrite s r v) = sail_pc s.
Proof.
  unfold sail_xwrite, sail_pc.
  destruct (sail_xreg r) as [x|] eqn:Hr; [|reflexivity].
  apply (register_lookup_set_other (ST.R_bitvector_64 x) sail_pc_reg v s).
  change (Z.eqb 18 (ST.num_of_register_bitvector_64 x) = false).
  apply Z.eqb_neq. apply sail_xreg_ordinal in Hr.
  pose proof (bv_unsigned_in_range 5 r). lia.
Qed.

Lemma xwrite_preserves_sail_nextpc s r v : sail_nextpc (sail_xwrite s r v) = sail_nextpc s.
Proof.
  unfold sail_xwrite, sail_nextpc.
  destruct (sail_xreg r) as [x|] eqn:Hr; [|reflexivity].
  apply (register_lookup_set_other (ST.R_bitvector_64 x) sail_nextpc_reg v s).
  change (Z.eqb 19 (ST.num_of_register_bitvector_64 x) = false).
  apply Z.eqb_neq. intro H. apply sail_xreg_ordinal in Hr as Hord.
  assert (bv_unsigned r = 0) as Hz by lia.
  apply sail_xreg_none in Hz. congruence.
Qed.

Local Lemma low_ordinal_write_preserves_xread r s v (dst : ST.register_bitvector_64) :
  (ST.num_of_register_bitvector_64 dst <= 19)%Z ->
  sail_xread (ST.register_set (ST.R_bitvector_64 dst) v s) r = sail_xread s r.
Proof.
  intro Hdst. unfold sail_xread.
  destruct (sail_xreg r) as [x|] eqn:Hx; [|reflexivity].
  apply (register_lookup_set_other (ST.R_bitvector_64 dst) (ST.R_bitvector_64 x) v s).
  change (Z.eqb (ST.num_of_register_bitvector_64 x) (ST.num_of_register_bitvector_64 dst) = false).
  apply Z.eqb_neq.
  assert (bv_unsigned r <> 0) as Hnz.
  { intro Hr. apply sail_xreg_none in Hr. congruence. }
  apply sail_xreg_ordinal in Hx.
  pose proof (bv_unsigned_in_range 5 r). lia.
Qed.

Lemma nextpc_write_preserves_xread s v r :
  sail_xread (put_sail_nextpc s v) r = sail_xread s r.
Proof. apply low_ordinal_write_preserves_xread. reflexivity. Qed.

Lemma pc_write_preserves_xread s v r :
  sail_xread (put_sail_pc s v) r = sail_xread s r.
Proof. apply low_ordinal_write_preserves_xread. vm_compute. discriminate. Qed.

Lemma sail_get_arch_pc_runs fallback s :
  exists tr, sail_run (with_registers fallback) (Sail.get_arch_pc tt)
    s (sail_pc s) s tr.
Proof. eexists. econstructor; [reflexivity | constructor]. Qed.

(* The 32-bit success path in [run_hart_active] writes PC + 4 to nextPC.
   This fragment factors out that register update from fetch and metadata. *)
Definition sail_prepare_fallthrough32 : ST.M unit :=
  ST.Defs.bind (Sail.get_arch_pc tt) (fun pc =>
    ST.Defs.write_reg sail_nextpc_reg (@add_vec_int 64 pc 4)).

Lemma sail_prepare_fallthrough32_exact fallback s :
  exists tr, sail_run (with_registers fallback) sail_prepare_fallthrough32
    s tt (put_sail_nextpc s (bv_add_Z (sail_pc s) 4)) tr.
Proof.
  assert (Hv : @add_vec_int 64 (sail_pc s) 4 = bv_add_Z (sail_pc s) 4).
  { change (bv_add (sail_pc s) (Z_to_bv 64 4) = bv_add_Z (sail_pc s) 4).
    apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity. }
  unfold sail_prepare_fallthrough32. destruct (sail_get_arch_pc_runs fallback s) as [tr Hpc].
  eexists. eapply sail_run_bind; [exact Hpc |].
  rewrite Hv. econstructor; [reflexivity | constructor].
Qed.

Lemma sail_tick_pc_runs fallback s :
  exists tr, sail_run (with_registers fallback) (Sail.tick_pc tt)
    s tt (put_sail_pc s (sail_nextpc s)) tr.
Proof.
  eexists. do 3 (econstructor; [reflexivity |]). constructor.
Qed.

Theorem tick_pc_agrees fallback h s target :
  R_xregs h s ->
  sail_nextpc s = target ->
  exists s' tr, sail_run (with_registers fallback) (Sail.tick_pc tt) s tt s' tr /\
    R_pc (set_pc h target) s' /\ R_xregs (set_pc h target) s'.
Proof.
  intros HR Htarget.
  destruct (sail_tick_pc_runs fallback s) as [tr Hrun].
  exists (put_sail_pc s (sail_nextpc s)), tr. split; [exact Hrun|].
  split.
  - unfold R_pc. change (target = sail_pc (put_sail_pc s (sail_nextpc s))).
    now rewrite sail_pc_put_pc.
  - intro r. rewrite pc_write_preserves_xread. exact (HR r).
Qed.

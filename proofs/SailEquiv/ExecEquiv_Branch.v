From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge PCBridge ExecEquiv_OpImm.

Import ListNotations.
Open Scope Z_scope.

Definition vm_bop (op : ST.bop) : BranchOp :=
  match op with
  | ST.BEQ => BrEQ | ST.BNE => BrNE | ST.BLT => BrLT
  | ST.BGE => BrGE | ST.BLTU => BrLTU | ST.BGEU => BrGEU
  end.

Definition sail_branch_test (op : ST.bop) (x y : word64) : bool :=
  match op with
  | ST.BEQ => @eq_vec 64 x y
  | ST.BNE => @neq_vec 64 x y
  | ST.BLT => @Sail.zopz0zI_s 64 x y
  | ST.BGE => @Sail.zopz0zKzJ_s 64 x y
  | ST.BLTU => @Sail.zopz0zI_u 64 x y
  | ST.BGEU => @Sail.zopz0zKzJ_u 64 x y
  end.

Local Lemma geb_decide a b : (a >=? b) = bool_decide (a >= b).
Proof.
  rewrite Z.geb_leb. destruct (b <=? a) eqn:H.
  - apply Z.leb_le in H. rewrite bool_decide_true; lia || reflexivity.
  - apply Z.leb_gt in H. rewrite bool_decide_false; lia.
Qed.

Lemma branch_test_agrees op x y :
  sail_branch_test op x y = eval_branch (vm_bop op) x y.
Proof.
  destruct op; cbn [sail_branch_test vm_bop eval_branch].
  - reflexivity.
  - change (negb (bool_decide (x = y)) = bool_decide (x <> y)).
    destruct (bool_decide (x = y)) eqn:H.
    + apply bool_decide_eq_true_1 in H. rewrite bool_decide_false.
      * reflexivity.
      * intro Hne. exact (Hne H).
    + apply bool_decide_eq_false_1 in H. now rewrite bool_decide_true.
  - apply ltb_decide.
  - apply geb_decide.
  - unfold Sail.zopz0zI_u. rewrite !(sail_uint_unsigned 64). apply ltb_decide.
  - unfold Sail.zopz0zKzJ_u. rewrite !(sail_uint_unsigned 64). apply geb_decide.
Qed.

Definition aligned_jump (target : word64) : Prop :=
  @access_vec_dec 64 target 0 = Z_to_bv 1 0 /\
  @access_vec_dec 64 target 1 = Z_to_bv 1 0.

(* A 4-byte-aligned target takes the success path regardless of Ext_Zca.
   The 2-byte-aligned/extension-dependent path is a separate obligation. *)
Lemma sail_jump_to_aligned target :
  aligned_jump target ->
  Sail.jump_to target = ST.Defs.bind (Sail.set_next_pc target)
    (fun _ => ST.returnM Sail.RETIRE_SUCCESS).
Proof.
  intros [H0 H1]. unfold Sail.jump_to. rewrite H0, H1. reflexivity.
Qed.

Lemma sail_aligned_jump_runs fallback s target :
  aligned_jump target ->
  exists tr, sail_run (with_registers fallback) (Sail.jump_to target)
    s Sail.RETIRE_SUCCESS (put_sail_nextpc s target) tr.
Proof.
  intro Halign. rewrite sail_jump_to_aligned by exact Halign.
  eexists. econstructor; [reflexivity | constructor].
Qed.

Local Lemma branch_shape imm (rs1 rs2 : reg_id) op :
  Sail.execute_BTYPE imm (ST.Regidx rs2) (ST.Regidx rs1) op =
    ST.Defs.bind
      (ST.Defs.bind (Sail.rX_bits (ST.Regidx rs1)) (fun x =>
        ST.Defs.bind (Sail.rX_bits (ST.Regidx rs2)) (fun y =>
          ST.returnM (sail_branch_test op x y))))
      (fun taken =>
        if taken then
          ST.Defs.bind (Sail.get_arch_pc tt) (fun pc =>
            Sail.jump_to (bv_add pc (sext64 imm)))
        else ST.returnM Sail.RETIRE_SUCCESS).
Proof. destruct op; reflexivity. Qed.

Theorem execute_branch_agrees fallback h s imm (rs1 rs2 : reg_id) op len :
  R_pc h s ->
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  let taken := eval_branch (vm_bop op) (read_xreg h rs1) (read_xreg h rs2) in
  let target := bv_add (hart_pc h) (sext64 imm) in
  (taken = true -> aligned_jump target) ->
  exists s' tr,
    sail_run (with_registers fallback) (Sail.execute_BTYPE imm (ST.Regidx rs2) (ST.Regidx rs1) op)
      s Sail.RETIRE_SUCCESS s' tr /\
    R_pc h s' /\ R_xregs h s' /\
    sail_nextpc s' = if taken then target else bv_add_Z (hart_pc h) len.
Proof.
  intros Hpc HR Hfall taken target Htarget.
  rewrite branch_shape.
  destruct (sail_rX_bits_runs fallback s rs1) as [tr1 Hr1].
  destruct (sail_rX_bits_runs fallback s rs2) as [tr2 Hr2].
  assert (Hv : sail_branch_test op (sail_xread s rs1) (sail_xread s rs2) = taken).
  { rewrite branch_test_agrees, <- !HR. reflexivity. }
  assert (Htest : sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.rX_bits (ST.Regidx rs1)) (fun x =>
      ST.Defs.bind (Sail.rX_bits (ST.Regidx rs2)) (fun y => ST.returnM (sail_branch_test op x y))))
    s taken s (tr1 ++ (tr2 ++ []))).
  { eapply sail_run_bind; [exact Hr1 |].
    eapply sail_run_bind; [exact Hr2 |].
    rewrite <- Hv. constructor. }
  destruct taken eqn:Ht.
  - destruct (sail_get_arch_pc_runs fallback s) as [tpc Hread].
    destruct (sail_aligned_jump_runs fallback s target (Htarget eq_refl)) as [tj Hjump].
    exists (put_sail_nextpc s target), ((tr1 ++ (tr2 ++ [])) ++ (tpc ++ tj)).
    split.
    + eapply sail_run_bind; [exact Htest |].
      eapply sail_run_bind; [exact Hread |].
      unfold R_pc in Hpc. rewrite <- Hpc. exact Hjump.
    + split.
      * unfold R_pc. now rewrite sail_pc_put_nextpc.
      * split.
        -- intro r. rewrite nextpc_write_preserves_xread. exact (HR r).
        -- apply sail_nextpc_put_nextpc.
  - exists s, ((tr1 ++ (tr2 ++ [])) ++ []). split.
    + eapply sail_run_bind; [exact Htest | constructor].
    + now repeat split.
Qed.

Corollary branch_and_pc_commit_agree fallback h s imm (rs1 rs2 : reg_id) op len :
  R_pc h s -> R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  let taken := eval_branch (vm_bop op) (read_xreg h rs1) (read_xreg h rs2) in
  let target := bv_add (hart_pc h) (sext64 imm) in
  (taken = true -> aligned_jump target) ->
  let next := if taken then target else bv_add_Z (hart_pc h) len in
  exists s' tr,
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.execute_BTYPE imm (ST.Regidx rs2) (ST.Regidx rs1) op)
        (fun _ => Sail.tick_pc tt)) s tt s' tr /\
    R_pc (set_pc h next) s' /\ R_xregs (set_pc h next) s'.
Proof.
  intros Hpc HR Hfall taken target Htarget next.
  destruct (execute_branch_agrees fallback h s imm rs1 rs2 op len Hpc HR Hfall Htarget)
    as (s1 & tr1 & Hb & _ & HR1 & Hnext).
  destruct (tick_pc_agrees fallback h s1 next HR1 Hnext) as (s2 & tr2 & Htick & Hrel).
  exists s2, (tr1 ++ tr2). split; [eapply sail_run_bind; eassumption | exact Hrel].
Qed.

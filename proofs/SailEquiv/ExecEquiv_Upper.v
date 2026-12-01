From Stdlib Require Import List ZArith.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge PCBridge.

Import ListNotations.
Open Scope Z_scope.

Definition upper_imm (imm : bv 20) : word64 := sext64 (bv_concat 32 imm (Z_to_bv 12 0)).

Local Lemma sail_upper_imm (imm : bv 20) :
  @Sail.sign_extend' 32 64 (@concat_vec 20 12 imm (Z_to_bv 12 0)) = upper_imm imm.
Proof. reflexivity. Qed.

Definition upper_result (h : HartState) imm (op : ST.uop) : word64 :=
  match op with
  | ST.LUI => upper_imm imm
  | ST.AUIPC => bv_add (hart_pc h) (upper_imm imm)
  end.

Theorem execute_upper_agrees fallback h s imm (rd : reg_id) op :
  R_pc h s -> R_xregs h s ->
  let v := upper_result h imm op in
  exists s' tr,
    sail_run (with_registers fallback) (Sail.execute_UTYPE imm (ST.Regidx rd) op)
      s Sail.RETIRE_SUCCESS s' tr /\
    R_pc (write_xreg h rd v) s' /\ R_xregs (write_xreg h rd v) s'.
Proof.
  intros Hpc HR v.
  destruct (sail_wX_bits_runs fallback s rd v) as [tw Hw].
  assert (Hx : R_xregs (write_xreg h rd v) (sail_xwrite s rd v)) by now apply R_xregs_write.
  assert (Hp : R_pc (write_xreg h rd v) (sail_xwrite s rd v)).
  { unfold R_pc in *. rewrite xwrite_preserves_sail_pc.
    unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); exact Hpc. }
  destruct op.
  - exists (sail_xwrite s rd v), (tw ++ []). split; [|now split].
    unfold Sail.execute_UTYPE.
    eapply (sail_run_bind _ (Sail.wX_bits (ST.Regidx rd) v)); [exact Hw | constructor].
  - destruct (sail_get_arch_pc_runs fallback s) as [tr Hr].
    exists (sail_xwrite s rd v), ((tr ++ []) ++ (tw ++ [])).
    split; [|now split].
    unfold Sail.execute_UTYPE.
    eapply sail_run_bind with (v := v) (s1 := s).
    + eapply sail_run_bind; [exact Hr |].
      unfold v, upper_result, R_pc in *. rewrite Hpc. constructor.
    + eapply sail_run_bind; [exact Hw | constructor].
Qed.

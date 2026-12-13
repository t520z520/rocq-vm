(** * Generated Sv39 permissions for an ordinary read-modify-write AMO *)
From Stdlib Require Import Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun Sv39Equiv Sv39EquivValidityRun Sv39EquivWalkBody.

Import Sv39Equiv Sv39EquivValidityRun.

Theorem sail_sv39_amo_permission_eq cs priv vm_priv op aq rl pte :
  sv39_permission_priv vm_priv priv ->
  pte_is_valid_shape pte = true ->
  pte_A pte = true ->
  pte_D pte = true ->
  Sail.check_PTE_permission (ST.Atomic (op, aq, rl, ST.Data, ST.Data)) priv ST.S_Stage
    (bv_bit (csr_mstatus cs) mstatus_MXR_bit)
    (bv_bit (csr_mstatus cs) mstatus_SUM_bit) (flags_of pte) (ext_of pte) tt =
    ST.returnM (if pte_check_perm cs vm_priv AccAMO pte
      then ST.PTE_Check_Success tt
      else ST.PTE_Check_Failure (tt, ST.PTE_No_Permission tt)).
Proof.
  intros Hpriv Hshape HA HD.
  unfold pte_is_valid_shape in Hshape.
  apply Bool.andb_true_iff in Hshape as [_ Hrw].
  unfold Sail.check_PTE_permission, flags_of, pte_check_perm.
  cbn beta zeta. rewrite pte_U_eq, pte_R_eq, pte_W_eq, pte_X_eq, HA, HD.
  destruct Hpriv;
    destruct (pte_R pte), (pte_W pte), (pte_X pte); cbn in Hrw; try discriminate;
    destruct (pte_U pte);
    destruct (bv_bit (csr_mstatus cs) mstatus_MXR_bit);
    destruct (bv_bit (csr_mstatus cs) mstatus_SUM_bit);
    reflexivity.
Qed.

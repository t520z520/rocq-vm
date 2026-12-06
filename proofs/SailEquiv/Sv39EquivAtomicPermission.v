(** * S-stage permission abstraction for LR/SC accesses

    The generated S-stage PTE permission check classifies LoadReserved Data
    exactly as Load Data and StoreConditional Data exactly as Store Data.
    Reservation ordering bits do not affect page-table permissions. *)
From Stdlib Require Import Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun Sv39Equiv Sv39EquivValidityRun Sv39EquivWalkBody.

Import Sv39Equiv Sv39EquivValidityRun.
Inductive sv39_atomic_permission_access : AccessType -> ST.MemoryAccessType ST.mem_payload -> Prop :=
| Sv39AtomicPermFetch : sv39_atomic_permission_access AccFetch (ST.InstructionFetch tt)
| Sv39AtomicPermLoad : sv39_atomic_permission_access AccLoad (ST.Load ST.Data)
| Sv39AtomicPermStore : sv39_atomic_permission_access AccStore (ST.Store ST.Data)
| Sv39AtomicPermLR aq rl :
    sv39_atomic_permission_access AccLoad (ST.LoadReserved (aq, rl, ST.Data))
| Sv39AtomicPermSC aq rl :
    sv39_atomic_permission_access AccStore (ST.StoreConditional (aq, rl, ST.Data))
| Sv39AtomicPermAMO op aq rl :
    sv39_atomic_permission_access AccAMO (ST.Atomic (op, aq, rl, ST.Data, ST.Data)).

Theorem sail_sv39_atomic_permission_eq cs priv vm_priv access vm_access pte :
  sv39_permission_priv vm_priv priv ->
  sv39_atomic_permission_access vm_access access ->
  pte_is_valid_shape pte = true ->
  pte_A pte = true ->
  ((vm_access = AccStore \/ vm_access = AccAMO) -> pte_D pte = true) ->
  Sail.check_PTE_permission access priv ST.S_Stage
    (bv_bit (csr_mstatus cs) mstatus_MXR_bit)
    (bv_bit (csr_mstatus cs) mstatus_SUM_bit) (flags_of pte) (ext_of pte) tt =
    ST.returnM (if pte_check_perm cs vm_priv vm_access pte
      then ST.PTE_Check_Success tt
      else ST.PTE_Check_Failure (tt, ST.PTE_No_Permission tt)).
Proof.
  intros Hpriv Haccess Hshape HA HD.
  unfold pte_is_valid_shape in Hshape.
  apply Bool.andb_true_iff in Hshape as [_ Hrw].
  unfold Sail.check_PTE_permission, flags_of, pte_check_perm.
  cbn beta zeta. rewrite pte_U_eq, pte_R_eq, pte_W_eq, pte_X_eq, HA.
  destruct Hpriv; destruct Haccess;
    destruct (pte_R pte), (pte_W pte), (pte_X pte); cbn in Hrw; try discriminate;
    destruct (pte_U pte);
    destruct (bv_bit (csr_mstatus cs) mstatus_MXR_bit);
    destruct (bv_bit (csr_mstatus cs) mstatus_SUM_bit);
    try solve [rewrite (HD (or_introl eq_refl)); reflexivity |
               rewrite (HD (or_intror eq_refl)); reflexivity];
    reflexivity.
Qed.

(** The two atomic cases specialize to the ordinary access classes used by
    the RocqVM page-table predicate. *)
Corollary sail_sv39_lr_permission_eq cs priv vm_priv aq rl pte :
  sv39_permission_priv vm_priv priv ->
  pte_is_valid_shape pte = true ->
  pte_A pte = true ->
  Sail.check_PTE_permission (ST.LoadReserved (aq, rl, ST.Data)) priv ST.S_Stage
    (bv_bit (csr_mstatus cs) mstatus_MXR_bit)
    (bv_bit (csr_mstatus cs) mstatus_SUM_bit) (flags_of pte) (ext_of pte) tt =
    ST.returnM (if pte_check_perm cs vm_priv AccLoad pte
      then ST.PTE_Check_Success tt
      else ST.PTE_Check_Failure (tt, ST.PTE_No_Permission tt)).
Proof.
  intros Hpriv Hshape HA.
  eapply sail_sv39_atomic_permission_eq; [exact Hpriv|constructor|exact Hshape|exact HA|].
  intros [H|H]; discriminate.
Qed.

Corollary sail_sv39_sc_permission_eq cs priv vm_priv aq rl pte :
  sv39_permission_priv vm_priv priv ->
  pte_is_valid_shape pte = true ->
  pte_A pte = true ->
  pte_D pte = true ->
  Sail.check_PTE_permission (ST.StoreConditional (aq, rl, ST.Data)) priv ST.S_Stage
    (bv_bit (csr_mstatus cs) mstatus_MXR_bit)
    (bv_bit (csr_mstatus cs) mstatus_SUM_bit) (flags_of pte) (ext_of pte) tt =
    ST.returnM (if pte_check_perm cs vm_priv AccStore pte
      then ST.PTE_Check_Success tt
      else ST.PTE_Check_Failure (tt, ST.PTE_No_Permission tt)).
Proof.
  intros Hpriv Hshape HA HD.
  eapply sail_sv39_atomic_permission_eq; [exact Hpriv|constructor|exact Hshape|exact HA|].
  intros _. exact HD.
Qed.

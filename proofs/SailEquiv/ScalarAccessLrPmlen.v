(** * Pointer-mask setup for explicit LR accesses *)
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  ScalarAccessPointerMask ScalarAccessPmaRangeComposition SailScalarPhysicalBus
  IrqEquivTimerProfile.

Lemma sail_lr_get_pmlen_eq (aq rl : bool) (eff : ST.Privilege) :
  Sail.get_pmlen (ST.LoadReserved (aq, rl, ST.Data)) eff =
  Sail.get_pmlen (ST.Load ST.Data) eff.
Proof.
  unfold Sail.get_pmlen, Sail.is_pmm_applicable.
  destruct eff; destruct aq, rl; cbn; reflexivity.
Qed.

(** In the quiet pointer-mask profile, the concrete LR pmlen run follows from
    the existing ordinary-load profile theorem because both accesses are
    explicit non-fetch data accesses for PMM applicability. *)
Theorem sail_scalar_lr_pmlen_from_disabled_fields cfg s mem priv aq rl :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s priv ->
  exists tr, sail_run (sail_scalar_physical_effects cfg)
    (Sail.get_pmlen (ST.LoadReserved (aq, rl, ST.Data)) (pmp_sail_priv priv))
    (s, mem) 0 (s, mem) tr.
Proof.
  intros HS Hpmm.
  destruct (sail_scalar_pmlen_from_disabled_fields cfg s mem priv false HS Hpmm)
    as [tr Hload].
  rewrite <- (sail_lr_get_pmlen_eq aq rl (pmp_sail_priv priv)) in Hload.
  exists tr. exact Hload.
Qed.

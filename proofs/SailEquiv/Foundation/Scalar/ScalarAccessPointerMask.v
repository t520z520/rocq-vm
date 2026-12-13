(** * Scalar address setup when the platform's PMM fields are disabled *)
From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  IrqEquivTimerProfile TrapEquivProjection SailScalarPhysicalBus SailBareTranslate
  ScalarAccessAddressing ScalarAccessPmaRangeComposition.

Import ListNotations.
Open Scope Z_scope.

Local Lemma senvcfg_sse_preserves_pmm (w : mword 64) (x : mword 1) :
  Sail._get_SEnvcfg_PMM (Sail._update_SEnvcfg_SSE w x) = Sail._get_SEnvcfg_PMM w.
Proof.
  unfold Sail._get_SEnvcfg_PMM, Sail._update_SEnvcfg_SSE,
    subrange_vec_dec, update_subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx, MachineWord.slice.
  rewrite !MachineWord.cast_idx_refl.
  exact (@extract_update_slice_other 64 w 32 2 3 1 x
    ltac:(lia) ltac:(lia) ltac:(right; lia)).
Qed.

Local Lemma scalar_senvcfg_pmm_read s :
  exists v tr,
    sail_run (with_registers reject_effects) (Sail.read_senvcfg tt) s v s tr /\
    Sail._get_SEnvcfg_PMM v =
      Sail._get_SEnvcfg_PMM (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s).
Proof.
  unfold Sail.read_senvcfg, Sail.inVirtualPrivilege.
  destruct (Sail.privLevel_is_virtual
    (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s)) eqn:Hvirtual.
  all: do 2 eexists; split;
    [do 4 (eapply SailRunNext; [reflexivity |]); rewrite Hvirtual;
     cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM]
    |apply senvcfg_sse_preserves_pmm].
  - eapply SailRunNext; [reflexivity | constructor].
  - constructor.
Qed.

Definition scalar_pmm_disabled (s : ST.regstate) (priv : PrivilegeMode) : Prop :=
  match priv with
  | PrivM => Sail._get_Seccfg_PMM (ST.register_lookup (ST.R_bitvector_64 ST.mseccfg) s) =
      MachineWord.N_to_word 2 0
  | PrivS => Sail._get_MEnvcfg_PMM (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
      MachineWord.N_to_word 2 0
  | PrivU => Sail._get_SEnvcfg_PMM (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 2 0
  end.

Local Lemma sail_scalar_pmm_disabled_runs s priv :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s priv ->
  exists tr, sail_run (with_registers reject_effects) (Sail.get_pmm (pmp_sail_priv priv))
    s ST.PMM_Disabled s tr.
Proof.
  intros HS Hmode. destruct priv; cbn [scalar_pmm_disabled pmp_sail_priv Sail.get_pmm] in *.
  - destruct (Ext_S_true_runs reject_effects s _ eq_refl HS) as [ts Henabled].
    destruct (scalar_senvcfg_pmm_read s) as (v & tc & Hread & Hfield).
    exists (ts ++ tc ++ []). eapply sail_run_bind; [exact Henabled|].
    cbn beta iota zeta. eapply sail_run_bind; [exact Hread|].
    cbn beta iota zeta. rewrite Hfield, Hmode. constructor.
  - eexists. eapply SailRunNext; [reflexivity|].
    cbn beta zeta. rewrite Hmode. constructor.
  - eexists. eapply SailRunNext; [reflexivity|].
    cbn beta zeta. rewrite Hmode. constructor.
Qed.

Theorem sail_scalar_pmlen_from_disabled_fields cfg s mem priv (store : bool) :
  let access := if store then ST.Store ST.Data else ST.Load ST.Data in
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s priv ->
  exists tr, sail_run (sail_scalar_physical_effects cfg)
      (Sail.get_pmlen access (pmp_sail_priv priv)) (s, mem) 0 (s, mem) tr.
Proof.
  intros access HS Hmode.
  assert (Happlicable : exists flag tr, sail_run (with_registers reject_effects)
      (Sail.is_pmm_applicable access (pmp_sail_priv priv)) s flag s tr).
  { destruct priv; unfold Sail.is_pmm_applicable; cbn [pmp_sail_priv].
    - do 2 eexists. eapply SailRunNext; [reflexivity|constructor].
    - do 2 eexists. eapply SailRunNext; [reflexivity|constructor].
    - rewrite SailBareTranslate.bind_return. do 2 eexists. constructor. }
  destruct Happlicable as (flag & ta & Hflag).
  destruct (sail_scalar_pmm_disabled_runs s priv HS Hmode) as [tp Hpmm].
  destruct (sail_scalar_pmlen_zero (with_registers reject_effects) priv access s flag ta Hflag
    (fun _ => ex_intro _ tp Hpmm)) as [t Hlength].
  exists t. exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical cfg mem _ _ _ _ _ _ Hlength).
Qed.

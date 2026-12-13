(** * Scalar virtual addressing with ordinary privilege and pointer masking disabled *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge Bitfield MemComposition
  PmpEquiv Sv39Equiv SailScalarPhysicalBus ScalarAccessPmaRangeComposition.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_pm_transform_va_zero (va : word64) :
  Sail.pm_transform_VA (ST.Virtaddr va) 0 = ST.Virtaddr va.
Proof.
  unfold Sail.pm_transform_VA. f_equal.
  unfold Sail.sign_extend', Operators_mwords.sign_extend, subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx. rewrite !MachineWord.cast_idx_refl.
  change (64 - 0 - 1) with 63.
  change (Z.to_N (63 + 1)) with 64%N.
  unfold Operators_mwords.exts_vec, MachineWord.sign_extend, MachineWord.slice, MachineWord.Z_idx.
  cbn. rewrite extract_all. apply bv_sign_extend_idemp.
Qed.

Theorem sail_scalar_transformed_address cfg h s mem rs (imm : mword 12) access ai w
    (priv : PrivilegeMode) mode mode_trace :
  R_xregs h s ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv priv ->
  ST.AccessInfo_pmlen ai = 0 ->
  sail_run (sail_scalar_physical_effects cfg) (Sail.satp_mode (pmp_sail_priv priv))
    (s, mem) mode (s, mem) mode_trace ->
  exists trace, sail_run (sail_scalar_physical_effects cfg)
    (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm) access ai (width_bytes_Z w))
    (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add (read_xreg h rs) (sext64 imm))))
    (s, mem) trace.
Proof.
  intros Hx Hpriv Hmask Hmode.
  destruct (sail_rX_bits_runs reject_effects s rs) as [rx Hrx].
  eexists. unfold Sail.get_transformed_data_addr, Sail.ext_data_get_addr.
  eapply sail_run_bind.
  { eapply sail_run_bind.
    - apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical. exact Hrx.
    - constructor. }
  cbn beta iota zeta. rewrite <- Hx.
  eapply sail_run_bind.
  { unfold Sail.transform_effective_address. rewrite Hpriv, Hmask. cbn beta iota zeta.
    assert (Hnonvirtual : (Instances.generic_eq (pmp_sail_priv priv) ST.VirtualSupervisor ||
      Instances.generic_eq (pmp_sail_priv priv) ST.VirtualUser)%bool = false) by (destruct priv; reflexivity).
    rewrite Hnonvirtual. eapply sail_run_bind; [exact Hmode |].
    cbn beta iota zeta. destruct (Instances.generic_eq mode ST.Bare).
    - rewrite MemComposition.pm_transform_PA_0. constructor.
    - rewrite scalar_pm_transform_va_zero. constructor. }
  constructor.
Qed.

Theorem sail_scalar_virtual_memory_active {S} (handle : effect_handler_on S)
    (priv : PrivilegeMode) (paged : bool) state trace :
  sail_run handle (Sail.satp_mode (pmp_sail_priv priv))
    state (if paged then ST.Sv39 else ST.Bare) state trace ->
  sail_run handle (Sail.is_vmem_active (pmp_sail_priv priv)) state paged state trace.
Proof.
  intro Hmode.
  unfold Sail.is_vmem_active.
  assert (Hnonvirtual : Sail.privLevel_is_virtual (pmp_sail_priv priv) = false) by (destruct priv; reflexivity).
  rewrite Hnonvirtual.
  replace trace with (trace ++ [])%list by now rewrite app_nil_r.
  eapply sail_run_bind; [exact Hmode |].
  destruct paged; constructor.
Qed.

Lemma sail_scalar_effective_privilege cs priv (store : bool) :
  let access := if store then ST.Store ST.Data else ST.Load ST.Data in
  let acc := if store then AccStore else AccLoad in
  let m := csr_mstatus cs in
  Sail._get_Mstatus_MPV m = Z_to_bv 1 0 ->
  (bv_bit m mstatus_MPRV_bit = true -> exists p, priv_of_bv (bv_extract 11 2 m) = Some p) ->
  Sail.effectivePrivilege access m (pmp_sail_priv priv) =
    ST.returnM (pmp_sail_priv (effective_priv cs priv acc)).
Proof.
  intros access acc m Hmpv Hmpp.
  assert (Hmprv : Sail._get_Mstatus_MPRV m = bv_extract 17 1 m).
  { unfold Sail._get_Mstatus_MPRV, subrange_vec_dec.
    rewrite !autocast_refl. unfold to_word_idx. now rewrite !MachineWord.cast_idx_refl. }
  assert (Hfield : Sail._get_Mstatus_MPP m = bv_extract 11 2 m).
  { unfold Sail._get_Mstatus_MPP, subrange_vec_dec.
    rewrite !autocast_refl. unfold to_word_idx. now rewrite !MachineWord.cast_idx_refl. }
  unfold Sail.effectivePrivilege, effective_priv. fold m.
  rewrite Hmprv, Sv39Equiv.sail_one_test_bit. change 17%N with mstatus_MPRV_bit.
  unfold access, acc.
  destruct store; cbv zeta iota in *;
    change (ST.not (ST.is_implicit_access (ST.Store ST.Data))) with true;
    change (ST.not (ST.is_implicit_access (ST.Load ST.Data))) with true;
    cbn [andb].
  all: destruct (bv_bit m mstatus_MPRV_bit) eqn:Hbit; [|reflexivity].
  all: destruct (Hmpp eq_refl) as (p & Hdecoded); rewrite Hdecoded, Hfield, Hmpv.
  all: set (field := bv_extract 11 2 m) in *.
  all: assert (Hencode : field = Sail.privLevel_to_bits (pmp_sail_priv p)).
  all: try solve [apply bv_eq; unfold priv_of_bv in Hdecoded;
    destruct (bv_unsigned field) as [|[[k|k|]|k|]|k] eqn:Hcode;
    try rewrite Hcode in Hdecoded; try discriminate Hdecoded;
    inversion Hdecoded; reflexivity].
  all: rewrite Hencode; destruct p; reflexivity.
Qed.

Theorem sail_scalar_default_access_info cfg s mem cs priv (store : bool) pmlen pmlen_trace :
  let access := if store then ST.Store ST.Data else ST.Load ST.Data in
  let acc := if store then AccStore else AccLoad in
  let eff := pmp_sail_priv (effective_priv cs priv acc) in
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = pmp_sail_priv priv ->
  Sail._get_Mstatus_MPV (csr_mstatus cs) = Z_to_bv 1 0 ->
  (bv_bit (csr_mstatus cs) mstatus_MPRV_bit = true ->
    exists p, priv_of_bv (bv_extract 11 2 (csr_mstatus cs)) = Some p) ->
  sail_run (sail_scalar_physical_effects cfg) (Sail.get_pmlen access eff)
    (s, mem) pmlen (s, mem) pmlen_trace ->
  exists trace, sail_run (sail_scalar_physical_effects cfg) (Sail.default_access_info access)
    (s, mem) {| ST.AccessInfo_eff_privilege := eff; ST.AccessInfo_pmlen := pmlen;
                ST.AccessInfo_as_guest := false |} (s, mem) trace.
Proof.
  intros access acc eff Hstatus Hcurrent Hmpv Hmpp Hmask.
  eexists. unfold Sail.default_access_info.
  econstructor; [reflexivity |]. econstructor; [reflexivity |].
  cbn beta iota zeta. rewrite Hstatus, Hcurrent.
  pose proof (sail_scalar_effective_privilege cs priv store Hmpv Hmpp) as Heff.
  cbv zeta in Heff. fold access acc eff in Heff.
  rewrite Heff, MemComposition.bind_return.
  eapply sail_run_bind; [exact Hmask | constructor].
Qed.

(** The generated applicable branch consults PMM; the other branch already
    returns zero. This statement keeps the actual MXR and PMM reads. *)
Theorem sail_scalar_pmlen_zero {S} (handle : effect_handler_on S)
    (priv : PrivilegeMode) access state applicable applicable_trace :
  sail_run handle (Sail.is_pmm_applicable access (pmp_sail_priv priv))
    state applicable state applicable_trace ->
  (applicable = true -> exists trace, sail_run handle (Sail.get_pmm (pmp_sail_priv priv))
    state ST.PMM_Disabled state trace) ->
  exists trace, sail_run handle (Sail.get_pmlen access (pmp_sail_priv priv))
    state 0 state trace.
Proof.
  intros Happ Hdisabled. unfold Sail.get_pmlen.
  destruct applicable.
  - destruct (Hdisabled eq_refl) as [trace Hmode].
    exists (applicable_trace ++ (trace ++ []))%list.
    eapply sail_run_bind; [exact Happ |].
    cbn beta iota zeta. eapply sail_run_bind; [exact Hmode | constructor].
  - exists (applicable_trace ++ [])%list.
    eapply sail_run_bind; [exact Happ | constructor].
Qed.

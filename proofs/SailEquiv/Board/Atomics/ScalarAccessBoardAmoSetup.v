(** * Generated setup runs for explicit AMO.D accesses *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  MemComposition SailScalarPhysicalBus HartStateEquiv XRegBridge
  ScalarAccessAddressing ScalarAccessPointerMask ScalarAccessPmaRangeComposition
  ScalarAccessPaging ScalarAccessBareTranslation AmoEquivRam IrqEquivTimerProfile.

Open Scope Z_scope.

Lemma sail_effective_privilege_amo_is_store sop (aq rl : bool) (m : mword 64)
    (p : ST.Privilege) :
  Sail.effectivePrivilege (sail_amo_access sop aq rl) m p =
  Sail.effectivePrivilege (ST.Store ST.Data) m p.
Proof. unfold Sail.effectivePrivilege, ST.is_implicit_access. reflexivity. Qed.

(** The explicit AMO privilege is exactly the store effective privilege. *)
Theorem sail_scalar_default_amo_access_info cfg s mem cs priv sop aq rl pmlen pmlen_trace :
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = pmp_sail_priv priv ->
  Sail._get_Mstatus_MPV (csr_mstatus cs) = Z_to_bv 1 0 ->
  (bv_bit (csr_mstatus cs) mstatus_MPRV_bit = true ->
    exists p, priv_of_bv (bv_extract 11 2 (csr_mstatus cs)) = Some p) ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.get_pmlen (sail_amo_access sop aq rl)
      (pmp_sail_priv (effective_priv cs priv AccAMO)))
    (s, mem) pmlen (s, mem) pmlen_trace ->
  exists trace, sail_run (sail_scalar_physical_effects cfg)
    (Sail.default_access_info (sail_amo_access sop aq rl))
    (s, mem)
    {| ST.AccessInfo_eff_privilege := pmp_sail_priv (effective_priv cs priv AccAMO);
       ST.AccessInfo_pmlen := pmlen; ST.AccessInfo_as_guest := false |}
    (s, mem) trace.
Proof.
  intros Hstatus Hcurrent Hmpv Hmpp Hmask.
  eexists. unfold Sail.default_access_info.
  econstructor; [reflexivity |]. econstructor; [reflexivity |].
  cbn beta iota zeta. rewrite Hstatus, Hcurrent.
  pose proof (sail_scalar_effective_privilege cs priv true Hmpv Hmpp) as Heff.
  cbv zeta in Heff.
  rewrite sail_effective_privilege_amo_is_store.
  rewrite Heff, MemComposition.bind_return.
  eapply sail_run_bind; [exact Hmask | constructor].
Qed.

Lemma sail_amo_get_pmlen_eq sop (aq rl : bool) (eff : ST.Privilege) :
  Sail.get_pmlen (sail_amo_access sop aq rl) eff =
  Sail.get_pmlen (ST.Store ST.Data) eff.
Proof.
  unfold Sail.get_pmlen, Sail.is_pmm_applicable.
  repeat lazymatch goal with
  | |- context [Instances.generic_neq (sail_amo_access sop aq rl) ?test] =>
      replace (Instances.generic_neq (sail_amo_access sop aq rl) test)
        with true by (destruct sop, aq, rl; reflexivity)
  | |- context [Instances.generic_neq (ST.Store ST.Data) ?test] =>
      replace (Instances.generic_neq (ST.Store ST.Data) test)
        with true by reflexivity
  end.
  reflexivity.
Qed.

Theorem sail_scalar_amo_pmlen_from_disabled_fields cfg s mem priv sop aq rl :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s priv ->
  exists tr, sail_run (sail_scalar_physical_effects cfg)
    (Sail.get_pmlen (sail_amo_access sop aq rl) (pmp_sail_priv priv))
    (s, mem) 0 (s, mem) tr.
Proof.
  intros HS Hpmm.
  destruct (sail_scalar_pmlen_from_disabled_fields cfg s mem priv true HS Hpmm)
    as [tr Hstore].
  rewrite <- (sail_amo_get_pmlen_eq sop aq rl (pmp_sail_priv priv)) in Hstore.
  exists tr. exact Hstore.
Qed.

(** On the Bare path the actual rs1 address is passed to the actual
    translation, while MPRV still controls the effective privilege. *)
Theorem sail_board_bare_amo_d_setup cfg h s mem sop aq rl rs1 :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccAMO in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let access := sail_amo_access sop aq rl in
  let addr := read_xreg h rs1 in
  let handle := sail_scalar_physical_effects cfg in
  R_xregs h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = pmp_sail_priv priv ->
  Sail._get_Mstatus_MPV (csr_mstatus cs) = Z_to_bv 1 0 ->
  (bv_bit (csr_mstatus cs) mstatus_MPRV_bit = true ->
    exists p, priv_of_bv (bv_extract 11 2 (csr_mstatus cs)) = Some p) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  exists ti ta tp ttaddr,
    sail_run handle (Sail.default_access_info access) (s, mem) ai (s, mem) ti /\
    sail_run handle
      (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) access ai 8)
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr addr)) (s, mem) ta /\
    sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
      (s, mem) (pmp_sail_priv priv) (s, mem) tp /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr addr) access (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr addr, ST.PBMT_PMA, tt)) (s, mem) ttaddr.
Proof.
  intros cs priv eff ai access addr handle Hregs Hstatus Hcurrent Hmpv Hmpp
    HS Hpmm Hprofile Hbare.
  destruct (sail_scalar_amo_pmlen_from_disabled_fields cfg s mem eff sop aq rl HS Hpmm)
    as [tmask Hmask].
  destruct (sail_scalar_default_amo_access_info cfg s mem cs priv sop aq rl 0
    tmask Hstatus Hcurrent Hmpv Hmpp Hmask) as [ti Hinfo].
  destruct (sail_scalar_satp_mode_agrees reject_effects cs eff s Hprofile) as [tmode Hmode].
  rewrite Hbare in Hmode.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    cfg mem _ _ _ _ _ _ Hmode) as Hmode_physical.
  destruct (sail_scalar_transformed_address cfg h s mem rs1 (Sail.zeros' 12)
    access ai W8 eff ST.Bare tmode Hregs eq_refl eq_refl Hmode_physical) as [ta Haddr].
  assert (Hoffset : @Sail.sign_extend' 12 64 (Sail.zeros' 12) = Sail.zeros' 64)
    by (apply bv_eq; vm_compute; reflexivity).
  rewrite Hoffset in Haddr.
  assert (Hadd : bv_add addr (sext64 (Sail.zeros' 12)) = addr).
  { apply bv_eq. rewrite bv_add_unsigned.
    replace (bv_unsigned (sext64 (Sail.zeros' 12))) with 0 by reflexivity.
    rewrite Z.add_0_r. apply bv_wrap_small, bv_unsigned_in_range. }
  change (sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) access ai 8)
    (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add addr (sext64 (Sail.zeros' 12)))))
    (s, mem) ta) in Haddr.
  rewrite Hadd in Haddr.
  destruct (sail_scalar_translate_bare cfg cs eff addr access s mem Hprofile Hbare eq_refl)
    as [ttaddr Htranslate].
  assert (Hcur : exists tp, sail_run handle
      (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
      (s, mem) (pmp_sail_priv priv) (s, mem) tp).
  { eexists. eapply SailRunNext with (v := pmp_sail_priv priv) (s1 := (s, mem)).
    - change (Some (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s, (s, mem)) =
        Some (pmp_sail_priv priv, (s, mem))).
      now rewrite Hcurrent.
    - constructor. }
  destruct Hcur as [tp Hcur].
  exists ti, ta, tp, ttaddr. repeat split; assumption.
Qed.

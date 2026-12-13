(** * Generated setup runs for explicit StoreConditional accesses *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  MemComposition SailScalarPhysicalBus HartStateEquiv XRegBridge
  ScalarAccessAddressing ScalarAccessPointerMask ScalarAccessPmaRangeComposition
  SailPostlude IrqEquivTimerProfile.

Open Scope Z_scope.

Lemma sail_effective_privilege_sc_is_store (aq rl : bool) (m : mword 64)
    (p : ST.Privilege) :
  Sail.effectivePrivilege (ST.StoreConditional (aq, rl, ST.Data)) m p =
  Sail.effectivePrivilege (ST.Store ST.Data) m p.
Proof. unfold Sail.effectivePrivilege, ST.is_implicit_access. reflexivity. Qed.

Lemma sail_sc_memory_trigger_before_disabled priv va bytes ai :
  Sail.match_memory_trigger_before priv
    (ST.TriggerAddress (ST.TriggerAddress_Store, Sail.bits_of_virtaddr va, bytes))
    (Sail.access_is_gva ai) = ST.returnM None.
Proof. unfold Sail.match_memory_trigger_before. rewrite sail_sdtrig_disabled. reflexivity. Qed.

Lemma sail_sc_memory_trigger_after_disabled priv va (data : mword 64) ai :
  Sail.match_memory_trigger_after priv
    (ST.TriggerStore (@existT Z
      (fun width => (mword 64 * mword (8 * width) * Z)%type) 8
      (Sail.bits_of_virtaddr va, data, 8)))
    (Sail.access_is_gva ai) = ST.returnM tt.
Proof. unfold Sail.match_memory_trigger_after. rewrite sail_sdtrig_disabled. reflexivity. Qed.

(** The explicit SC privilege is exactly the store effective privilege. *)
Theorem sail_scalar_default_sc_access_info cfg s mem cs priv aq rl pmlen pmlen_trace :
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = pmp_sail_priv priv ->
  Sail._get_Mstatus_MPV (csr_mstatus cs) = Z_to_bv 1 0 ->
  (bv_bit (csr_mstatus cs) mstatus_MPRV_bit = true ->
    exists p, priv_of_bv (bv_extract 11 2 (csr_mstatus cs)) = Some p) ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.get_pmlen (ST.StoreConditional (aq, rl, ST.Data))
      (pmp_sail_priv (effective_priv cs priv AccStore)))
    (s, mem) pmlen (s, mem) pmlen_trace ->
  exists trace, sail_run (sail_scalar_physical_effects cfg)
    (Sail.default_access_info (ST.StoreConditional (aq, rl, ST.Data)))
    (s, mem)
    {| ST.AccessInfo_eff_privilege := pmp_sail_priv (effective_priv cs priv AccStore);
       ST.AccessInfo_pmlen := pmlen; ST.AccessInfo_as_guest := false |}
    (s, mem) trace.
Proof.
  intros Hstatus Hcurrent Hmpv Hmpp Hmask.
  eexists. unfold Sail.default_access_info.
  econstructor; [reflexivity |]. econstructor; [reflexivity |].
  cbn beta iota zeta. rewrite Hstatus, Hcurrent.
  pose proof (sail_scalar_effective_privilege cs priv true Hmpv Hmpp) as Heff.
  cbv zeta in Heff.
  rewrite sail_effective_privilege_sc_is_store.
  rewrite Heff, MemComposition.bind_return.
  eapply sail_run_bind; [exact Hmask | constructor].
Qed.

Lemma sail_sc_get_pmlen_eq (aq rl : bool) (eff : ST.Privilege) :
  Sail.get_pmlen (ST.StoreConditional (aq, rl, ST.Data)) eff =
  Sail.get_pmlen (ST.Store ST.Data) eff.
Proof.
  unfold Sail.get_pmlen, Sail.is_pmm_applicable.
  destruct eff; destruct aq, rl; cbn; reflexivity.
Qed.

Theorem sail_scalar_sc_pmlen_from_disabled_fields cfg s mem priv aq rl :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s priv ->
  exists tr, sail_run (sail_scalar_physical_effects cfg)
    (Sail.get_pmlen (ST.StoreConditional (aq, rl, ST.Data)) (pmp_sail_priv priv))
    (s, mem) 0 (s, mem) tr.
Proof.
  intros HS Hpmm.
  destruct (sail_scalar_pmlen_from_disabled_fields cfg s mem priv true HS Hpmm)
    as [tr Hstore].
  rewrite <- (sail_sc_get_pmlen_eq aq rl (pmp_sail_priv priv)) in Hstore.
  exists tr. exact Hstore.
Qed.

(** Generated SC default info and address setup from a real pmlen run and a
    real satp mode run. The caller supplies pmlen=0 for the quiet-PMM case. *)
Theorem sail_scalar_sc_setup cfg h s mem cs priv aq rl rs1 (imm : mword 12)
    w pmlen pmlen_trace mode mode_trace :
  R_xregs h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = pmp_sail_priv priv ->
  Sail._get_Mstatus_MPV (csr_mstatus cs) = Z_to_bv 1 0 ->
  (bv_bit (csr_mstatus cs) mstatus_MPRV_bit = true ->
    exists p, priv_of_bv (bv_extract 11 2 (csr_mstatus cs)) = Some p) ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.get_pmlen (ST.StoreConditional (aq, rl, ST.Data))
      (pmp_sail_priv (effective_priv cs priv AccStore)))
    (s, mem) pmlen (s, mem) pmlen_trace ->
  pmlen = 0 ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.satp_mode (pmp_sail_priv (effective_priv cs priv AccStore)))
    (s, mem) mode (s, mem) mode_trace ->
  exists info_trace address_trace,
    sail_run (sail_scalar_physical_effects cfg)
      (Sail.default_access_info (ST.StoreConditional (aq, rl, ST.Data)))
      (s, mem)
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv (effective_priv cs priv AccStore);
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
      (s, mem) info_trace /\
    sail_run (sail_scalar_physical_effects cfg)
      (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.sign_extend' 64 imm)
        (ST.StoreConditional (aq, rl, ST.Data))
        {| ST.AccessInfo_eff_privilege := pmp_sail_priv (effective_priv cs priv AccStore);
           ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
        (width_bytes_Z w))
      (s, mem)
      (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add (read_xreg h rs1) (sext64 imm))))
      (s, mem) address_trace.
Proof.
  intros Hx Hstatus Hcurrent Hmpv Hmpp Hmask Hzero Hmode.
  subst pmlen.
  destruct (sail_scalar_default_sc_access_info cfg s mem cs priv aq rl 0
    pmlen_trace Hstatus Hcurrent Hmpv Hmpp Hmask) as [ti Hinfo].
  destruct (sail_scalar_transformed_address cfg h s mem rs1 imm
    (ST.StoreConditional (aq, rl, ST.Data))
    {| ST.AccessInfo_eff_privilege := pmp_sail_priv (effective_priv cs priv AccStore);
       ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
    w (effective_priv cs priv AccStore) mode mode_trace
    Hx eq_refl eq_refl Hmode) as [ta Haddr].
  exists ti, ta. split; [exact Hinfo | exact Haddr].
Qed.

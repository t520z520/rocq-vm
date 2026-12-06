(** * Generated setup runs for explicit LoadReserved accesses *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  MemComposition SailScalarPhysicalBus HartStateEquiv XRegBridge
  ScalarAccessAddressing SailPostlude.

Open Scope Z_scope.

Lemma sail_effective_privilege_lr_is_load (aq rl : bool) (m : mword 64)
    (p : ST.Privilege) :
  Sail.effectivePrivilege (ST.LoadReserved (aq, rl, ST.Data)) m p =
  Sail.effectivePrivilege (ST.Load ST.Data) m p.
Proof. unfold Sail.effectivePrivilege, ST.is_implicit_access. reflexivity. Qed.

(** Sdtrig is disabled by the generated configuration, so the two explicit
    memory trigger checks in an LR are always inert. *)
Lemma sail_lr_memory_trigger_before_disabled priv va bytes ai :
  Sail.match_memory_trigger_before priv
    (ST.TriggerAddress (ST.TriggerAddress_Load, Sail.bits_of_virtaddr va, bytes))
    (Sail.access_is_gva ai) = ST.returnM None.
Proof. unfold Sail.match_memory_trigger_before. rewrite sail_sdtrig_disabled. reflexivity. Qed.

Lemma sail_lr_memory_trigger_after_disabled priv va (data : mword 64) ai :
  Sail.match_memory_trigger_after priv
    (ST.TriggerLoadData (@existT Z
      (fun width => (mword 64 * mword (8 * width) * Z)%type) 8
      (Sail.bits_of_virtaddr va, data, 8)))
    (Sail.access_is_gva ai) = ST.returnM tt.
Proof. unfold Sail.match_memory_trigger_after. rewrite sail_sdtrig_disabled. reflexivity. Qed.

(** In an explicit LR, effective privilege is the ordinary load effective
    privilege. This derives the generated info record from the actual pmlen
    run and the register relation. *)
Theorem sail_scalar_default_lr_access_info cfg s mem cs priv aq rl pmlen pmlen_trace :
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = pmp_sail_priv priv ->
  Sail._get_Mstatus_MPV (csr_mstatus cs) = Z_to_bv 1 0 ->
  (bv_bit (csr_mstatus cs) mstatus_MPRV_bit = true ->
    exists p, priv_of_bv (bv_extract 11 2 (csr_mstatus cs)) = Some p) ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.get_pmlen (ST.LoadReserved (aq, rl, ST.Data))
      (pmp_sail_priv (effective_priv cs priv AccLoad)))
    (s, mem) pmlen (s, mem) pmlen_trace ->
  exists trace, sail_run (sail_scalar_physical_effects cfg)
    (Sail.default_access_info (ST.LoadReserved (aq, rl, ST.Data)))
    (s, mem)
    {| ST.AccessInfo_eff_privilege := pmp_sail_priv (effective_priv cs priv AccLoad);
       ST.AccessInfo_pmlen := pmlen; ST.AccessInfo_as_guest := false |}
    (s, mem) trace.
Proof.
  intros Hstatus Hcurrent Hmpv Hmpp Hmask.
  eexists. unfold Sail.default_access_info.
  econstructor; [reflexivity |]. econstructor; [reflexivity |].
  cbn beta iota zeta. rewrite Hstatus, Hcurrent.
  pose proof (sail_scalar_effective_privilege cs priv false Hmpv Hmpp) as Heff.
  cbv zeta in Heff.
  rewrite sail_effective_privilege_lr_is_load.
  rewrite Heff, MemComposition.bind_return.
  eapply sail_run_bind; [exact Hmask | constructor].
Qed.

(** Pair the generated LR info and transformed-address runs. The caller still
    supplies the machine-mode/paging observation used by the address code. *)
Theorem sail_scalar_lr_setup cfg h s mem cs priv aq rl rs1 (imm : mword 12)
    w pmlen pmlen_trace mode mode_trace :
  R_xregs h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = pmp_sail_priv priv ->
  Sail._get_Mstatus_MPV (csr_mstatus cs) = Z_to_bv 1 0 ->
  (bv_bit (csr_mstatus cs) mstatus_MPRV_bit = true ->
    exists p, priv_of_bv (bv_extract 11 2 (csr_mstatus cs)) = Some p) ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.get_pmlen (ST.LoadReserved (aq, rl, ST.Data))
      (pmp_sail_priv (effective_priv cs priv AccLoad)))
    (s, mem) pmlen (s, mem) pmlen_trace ->
  pmlen = 0 ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.satp_mode (pmp_sail_priv (effective_priv cs priv AccLoad)))
    (s, mem) mode (s, mem) mode_trace ->
  exists info_trace address_trace,
    sail_run (sail_scalar_physical_effects cfg)
      (Sail.default_access_info (ST.LoadReserved (aq, rl, ST.Data)))
      (s, mem)
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv (effective_priv cs priv AccLoad);
         ST.AccessInfo_pmlen := pmlen; ST.AccessInfo_as_guest := false |}
      (s, mem) info_trace /\
    sail_run (sail_scalar_physical_effects cfg)
      (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.sign_extend' 64 imm)
        (ST.LoadReserved (aq, rl, ST.Data))
        {| ST.AccessInfo_eff_privilege := pmp_sail_priv (effective_priv cs priv AccLoad);
           ST.AccessInfo_pmlen := pmlen; ST.AccessInfo_as_guest := false |}
        (width_bytes_Z w))
      (s, mem)
      (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add (read_xreg h rs1) (sext64 imm))))
      (s, mem) address_trace.
Proof.
  intros Hx Hstatus Hcurrent Hmpv Hmpp Hmask Hzero Hmode.
  destruct (sail_scalar_default_lr_access_info cfg s mem cs priv aq rl pmlen
    pmlen_trace Hstatus Hcurrent Hmpv Hmpp Hmask) as [ti Hinfo].
  subst pmlen.
  destruct (sail_scalar_transformed_address cfg h s mem rs1 imm
    (ST.LoadReserved (aq, rl, ST.Data))
    {| ST.AccessInfo_eff_privilege := pmp_sail_priv (effective_priv cs priv AccLoad);
       ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
    w (effective_priv cs priv AccLoad) mode mode_trace
    Hx eq_refl eq_refl Hmode) as [ta Haddr].
  exists ti, ta. split; [exact Hinfo | exact Haddr].
Qed.

(** * Effective-privilege PMA denials through generated scalar wrappers *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessSailPma ScalarAccessSailPmaFault
  ScalarAccessPmpTable SailScalarPhysicalBusEmbed ScalarAccessPmpScan
  Sv39EquivPmpScan HartStateEquiv PmpEquiv PmpEquivTor ScalarAccessPolicy.

Open Scope Z_scope.

Local Lemma scalar_register_run_embeds_into_physical cfg mem A (m : ST.M A)
    s v s' tr :
  sail_run (with_registers reject_effects) m s v s' tr ->
  sail_run (sail_scalar_physical_effects cfg) m (s, mem) v (s', mem) tr.
Proof.
  apply (sail_run_embed (with_registers reject_effects)
    (sail_scalar_physical_effects cfg) (fun s => (s, mem))).
  intros U oc sr answer sr' H. destruct oc;
    cbn [with_registers reject_effects] in H; try discriminate;
    inversion H; subst; reflexivity.
Qed.

Local Ltac scalar_pmp_result_to Hrun acc ok target Hok :=
  lazymatch type of Hrun with
  | sail_run _ _ _ ?result _ _ =>
      let Hresult := fresh "Hresult" in
      assert (Hresult : result = target) by
        (change (scalar_pmp_result acc ok = target);
         unfold scalar_pmp_result; rewrite Hok; reflexivity);
      rewrite Hresult in Hrun
  end.

Local Lemma scalar_physical_pma_denied_prioritizes_pmp {S}
    (handle : effect_handler_on S) access addr width priv e s0 s1 s2
    tpma tpmp :
  sail_run handle (Sail.pmaCheck addr width access ST.PBMT_PMA false)
    s0 (Values.Err e) s1 tpma ->
  sail_run handle (Sail.pmpCheck addr width access priv)
    s1 None s2 tpmp ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority access ST.PBMT_PMA priv addr width false)
    s0 (Values.Err e) s2 (tpma ++ tpmp).
Proof.
  intros Hpma Hpmp. unfold Sail.check_pma_with_pmp_priority.
  eapply sail_run_bind; [exact Hpma |]. cbn beta iota zeta.
  rewrite <- (app_nil_r tpmp).
  eapply sail_run_bind; [exact Hpmp | constructor].
Qed.

Local Lemma scalar_physical_pma_denied_by_pmp {S}
    (handle : effect_handler_on S) access addr width priv e s0 s1 s2
    tpma tpmp :
  sail_run handle (Sail.pmaCheck addr width access ST.PBMT_PMA false)
    s0 (Values.Err e) s1 tpma ->
  sail_run handle (Sail.pmpCheck addr width access priv)
    s1 (Some e) s2 tpmp ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority access ST.PBMT_PMA priv addr width false)
    s0 (Values.Err e) s2 (tpma ++ tpmp).
Proof.
  intros Hpma Hpmp. unfold Sail.check_pma_with_pmp_priority.
  eapply sail_run_bind; [exact Hpma |]. cbn beta iota zeta.
  rewrite <- (app_nil_r tpmp).
  eapply sail_run_bind; [exact Hpmp | constructor].
Qed.

(** PMA denial is independent of the effective privilege. The PMP scan is
    generated from the source PMP CSRs at exactly that effective privilege;
    whether PMP allows or also denies, the generated priority checker returns
    the PMA load fault at the original physical address. *)
Theorem sail_effective_load_pma_denial_from_tables cfg bcfg cs s mem pa width
    priv :
  Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s) ->
  0 < width <= 8 ->
  bv_unsigned pa + width < 2 ^ 64 ->
  paddr_valid pa = true ->
  pma_check_range cfg pa width AccLoad false false = None ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.checked_mem_read (ST.Load ST.Data) ST.PBMT_PMA
      (pmp_sail_priv (effective_priv cs priv AccLoad)) (ST.Physaddr pa) width
      false false false false)
    (s, mem)
    (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt))
    (s, mem) tr.
Proof.
  intros Hregions Hwidth Hbound Hvalid Hpma Hpmp Hlegal.
  destruct mem as [rom ram].
  set (eff := effective_priv cs priv AccLoad).
  destruct (sail_scalar_pmp_scan_from_table_on_board bcfg rom cs s ram pa width
      eff AccLoad Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as [tpmp Hscan].
  destruct (pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa) width
      AccLoad all_pmp_indices) eqn:Hallow.
  - scalar_pmp_result_to Hscan AccLoad
      (pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa) width AccLoad all_pmp_indices)
      (@None ST.ExceptionType) Hallow.
    cbn [pmp_sail_access pmp_sail_priv] in Hscan.
    destruct (sail_scalar_pma_check_matches_source cfg s false pa width
      Hregions Hwidth Hbound Hvalid) as [tpma Hma].
    rewrite Hpma in Hma. cbn in Hma.
    pose proof (scalar_register_run_embeds_into_physical bcfg
      (mkSailPhysicalMemory rom ram) _ _ _ _ _ _ Hma) as Hma'.
    pose proof (scalar_physical_pma_denied_prioritizes_pmp
      (sail_scalar_physical_effects bcfg) (ST.Load ST.Data) (ST.Physaddr pa)
      width (pmp_sail_priv eff) (ST.E_Load_Access_Fault tt)
      (s, mkSailPhysicalMemory rom ram) (s, mkSailPhysicalMemory rom ram)
      (s, mkSailPhysicalMemory rom ram) tpma tpmp Hma' Hscan) as Hcheck.
    exists (tpma ++ tpmp). exact (sail_checked_scalar_load_pma_fault bcfg (pmp_sail_priv eff)
      (ST.Physaddr pa) width s (mkSailPhysicalMemory rom ram)
      (ST.E_Load_Access_Fault tt) s (mkSailPhysicalMemory rom ram)
      (tpma ++ tpmp) Hcheck).
  - scalar_pmp_result_to Hscan AccLoad
      (pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa) width AccLoad all_pmp_indices)
      (Some (pmp_sail_fault AccLoad)) Hallow.
    cbn [pmp_sail_access pmp_sail_priv pmp_sail_fault] in Hscan.
    destruct (sail_scalar_pma_check_matches_source cfg s false pa width
      Hregions Hwidth Hbound Hvalid) as [tpma Hma].
    rewrite Hpma in Hma. cbn in Hma.
    pose proof (scalar_register_run_embeds_into_physical bcfg
      (mkSailPhysicalMemory rom ram) _ _ _ _ _ _ Hma) as Hma'.
    pose proof (scalar_physical_pma_denied_by_pmp
      (sail_scalar_physical_effects bcfg) (ST.Load ST.Data) (ST.Physaddr pa)
      width (pmp_sail_priv eff) (ST.E_Load_Access_Fault tt)
      (s, mkSailPhysicalMemory rom ram) (s, mkSailPhysicalMemory rom ram)
      (s, mkSailPhysicalMemory rom ram) tpma tpmp Hma' Hscan) as Hcheck.
    exists (tpma ++ tpmp). exact (sail_checked_scalar_load_pma_fault bcfg (pmp_sail_priv eff)
      (ST.Physaddr pa) width s (mkSailPhysicalMemory rom ram)
      (ST.E_Load_Access_Fault tt) s (mkSailPhysicalMemory rom ram)
      (tpma ++ tpmp) Hcheck).
Qed.

(** The generated store wrapper has the same effective-privilege table scan;
    both PMA-only and combined PMA/PMP denials surface the access fault with
    the original physical address. *)
Theorem sail_effective_store_pma_denial_from_tables cfg bcfg cs s mem pa width
    priv :
  Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s) ->
  0 < width <= 8 ->
  bv_unsigned pa + width < 2 ^ 64 ->
  paddr_valid pa = true ->
  pma_check_range cfg pa width AccStore false false = None ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.mem_write_ea (ST.Physaddr pa) width
      (pmp_sail_priv (effective_priv cs priv AccStore))
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
    (s, mem)
    (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt))
    (s, mem) tr.
Proof.
  intros Hregions Hwidth Hbound Hvalid Hpma Hpmp Hlegal.
  destruct mem as [rom ram].
  set (eff := effective_priv cs priv AccStore).
  destruct (sail_scalar_pmp_scan_from_table_on_board bcfg rom cs s ram pa width
      eff AccStore Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as [tpmp Hscan].
  destruct (pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa) width
      AccStore all_pmp_indices) eqn:Hallow.
  - scalar_pmp_result_to Hscan AccStore
      (pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa) width AccStore all_pmp_indices)
      (@None ST.ExceptionType) Hallow.
    cbn [pmp_sail_access pmp_sail_priv] in Hscan.
    destruct (sail_scalar_pma_check_matches_source cfg s true pa width
      Hregions Hwidth Hbound Hvalid) as [tpma Hma].
    rewrite Hpma in Hma. cbn in Hma.
    pose proof (scalar_register_run_embeds_into_physical bcfg
      (mkSailPhysicalMemory rom ram) _ _ _ _ _ _ Hma) as Hma'.
    pose proof (scalar_physical_pma_denied_prioritizes_pmp
      (sail_scalar_physical_effects bcfg) (ST.Store ST.Data) (ST.Physaddr pa)
      width (pmp_sail_priv eff) (ST.E_SAMO_Access_Fault tt)
      (s, mkSailPhysicalMemory rom ram) (s, mkSailPhysicalMemory rom ram)
      (s, mkSailPhysicalMemory rom ram) tpma tpmp Hma' Hscan) as Hcheck.
    exists (tpma ++ tpmp). exact (sail_scalar_store_pma_fault bcfg (pmp_sail_priv eff)
      (ST.Physaddr pa) width s (mkSailPhysicalMemory rom ram)
      (ST.E_SAMO_Access_Fault tt) s (mkSailPhysicalMemory rom ram)
      (tpma ++ tpmp) Hcheck).
  - scalar_pmp_result_to Hscan AccStore
      (pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa) width AccStore all_pmp_indices)
      (Some (pmp_sail_fault AccStore)) Hallow.
    cbn [pmp_sail_access pmp_sail_priv pmp_sail_fault] in Hscan.
    destruct (sail_scalar_pma_check_matches_source cfg s true pa width
      Hregions Hwidth Hbound Hvalid) as [tpma Hma].
    rewrite Hpma in Hma. cbn in Hma.
    pose proof (scalar_register_run_embeds_into_physical bcfg
      (mkSailPhysicalMemory rom ram) _ _ _ _ _ _ Hma) as Hma'.
    pose proof (scalar_physical_pma_denied_by_pmp
      (sail_scalar_physical_effects bcfg) (ST.Store ST.Data) (ST.Physaddr pa)
      width (pmp_sail_priv eff) (ST.E_SAMO_Access_Fault tt)
      (s, mkSailPhysicalMemory rom ram) (s, mkSailPhysicalMemory rom ram)
      (s, mkSailPhysicalMemory rom ram) tpma tpmp Hma' Hscan) as Hcheck.
    exists (tpma ++ tpmp). exact (sail_scalar_store_pma_fault bcfg (pmp_sail_priv eff)
      (ST.Physaddr pa) width s (mkSailPhysicalMemory rom ram)
      (ST.E_SAMO_Access_Fault tt) s (mkSailPhysicalMemory rom ram)
      (tpma ++ tpmp) Hcheck).
Qed.

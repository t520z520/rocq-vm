(** * Bare scalar PMA range faults at the Sail/source boundary *)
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

Local Lemma sail_scalar_pma_priority_fault {S} (handle : effect_handler_on S)
    access addr width priv e s0 s1 s2 tpma tpmp :
  sail_run handle (Sail.pmaCheck addr width access ST.PBMT_PMA false)
    s0 (Values.Err e) s1 tpma ->
  sail_run handle (Sail.pmpCheck addr width access priv)
    s1 None s2 tpmp ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority access ST.PBMT_PMA priv addr width false)
    s0 (Values.Err e) s2 (tpma ++ tpmp).
Proof.
  intros Hpma Hpmp. unfold Sail.check_pma_with_pmp_priority.
  eapply sail_run_bind; [exact Hpma |].
  cbn beta iota zeta. rewrite <- (app_nil_r tpmp).
  eapply sail_run_bind; [exact Hpmp | constructor].
Qed.

Local Lemma sail_scalar_pma_priority_fault_some {S} (handle : effect_handler_on S)
    access addr width priv e s0 s1 s2 tpma tpmp :
  sail_run handle (Sail.pmaCheck addr width access ST.PBMT_PMA false)
    s0 (Values.Err e) s1 tpma ->
  sail_run handle (Sail.pmpCheck addr width access priv)
    s1 (Some e) s2 tpmp ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority access ST.PBMT_PMA priv addr width false)
    s0 (Values.Err e) s2 (tpma ++ tpmp).
Proof.
  intros Hpma Hpmp. unfold Sail.check_pma_with_pmp_priority.
  eapply sail_run_bind; [exact Hpma |].
  cbn beta iota zeta. rewrite <- (app_nil_r tpmp).
  eapply sail_run_bind; [exact Hpmp | constructor].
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

(** ScalarAccessSailPma supplies the generated PMA decision from a related
    region table. Its run is register-only, so it lifts directly to the scalar
    physical handler. The remaining PMP priority run is an explicit premise. *)
Theorem sail_scalar_load_priority_fault_from_tables cfg bcfg s mem pa width
    tpmp :
  Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s) ->
  0 < width <= 8 ->
  bv_unsigned pa + width < 2 ^ 64 ->
  paddr_valid pa = true ->
  pma_check_range cfg pa width AccLoad false false = None ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmpCheck (ST.Physaddr pa) width (ST.Load ST.Data) ST.Machine)
    (s, mem) None (s, mem) tpmp ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA ST.Machine
      (ST.Physaddr pa) width false)
    (s, mem) (Values.Err (ST.E_Load_Access_Fault tt)) (s, mem) tr.
Proof.
  intros Hregions Hwidth Hbound Hvalid Hpma Hpmp.
  destruct (sail_scalar_pma_check_matches_source cfg s false pa width
    Hregions Hwidth Hbound Hvalid) as [tpma Hrun].
  rewrite Hpma in Hrun. cbn in Hrun.
  pose proof (scalar_register_run_embeds_into_physical bcfg mem _ _ _ _ _ _ Hrun) as Hrun'.
  eexists. eapply sail_scalar_pma_priority_fault; [exact Hrun' | exact Hpmp].
Qed.

Theorem sail_scalar_store_priority_fault_from_tables cfg bcfg s mem pa width
    tpmp :
  Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s) ->
  0 < width <= 8 ->
  bv_unsigned pa + width < 2 ^ 64 ->
  paddr_valid pa = true ->
  pma_check_range cfg pa width AccStore false false = None ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmpCheck (ST.Physaddr pa) width (ST.Store ST.Data) ST.Machine)
    (s, mem) None (s, mem) tpmp ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA ST.Machine
      (ST.Physaddr pa) width false)
    (s, mem) (Values.Err (ST.E_SAMO_Access_Fault tt)) (s, mem) tr.
Proof.
  intros Hregions Hwidth Hbound Hvalid Hpma Hpmp.
  destruct (sail_scalar_pma_check_matches_source cfg s true pa width
    Hregions Hwidth Hbound Hvalid) as [tpma Hrun].
  rewrite Hpma in Hrun. cbn in Hrun.
  pose proof (scalar_register_run_embeds_into_physical bcfg mem _ _ _ _ _ _ Hrun) as Hrun'.
  eexists. eapply sail_scalar_pma_priority_fault; [exact Hrun' | exact Hpmp].
Qed.

(** PMP table scans can supply either result. If the PMP also denies a load or
    store, it reports the same architectural access fault as the PMA denial;
    priority therefore preserves that result without an allow premise. *)
Theorem sail_scalar_load_priority_fault_from_pmp_table cfg bcfg cs s mem pa width :
  Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s) ->
  0 < width <= 8 ->
  bv_unsigned pa + width < 2 ^ 64 ->
  paddr_valid pa = true ->
  pma_check_range cfg pa width AccLoad false false = None ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA ST.Machine
      (ST.Physaddr pa) width false)
    (s, mem) (Values.Err (ST.E_Load_Access_Fault tt)) (s, mem) tr.
Proof.
  intros Hregions Hwidth Hbound Hvalid Hpma Hpmp Hlegal.
  destruct mem as [rom ram].
  destruct (sail_scalar_pmp_scan_from_table_on_board bcfg rom cs s ram pa width
    PrivM AccLoad Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as [tpmp Hscan].
  destruct (pmp_check_loop (csr_pmp cs) PrivM (bv_unsigned pa) width
    AccLoad all_pmp_indices) eqn:Hallow.
  - scalar_pmp_result_to Hscan AccLoad
      (pmp_check_loop (csr_pmp cs) PrivM (bv_unsigned pa) width AccLoad all_pmp_indices)
      (@None ST.ExceptionType) Hallow.
    cbn [pmp_sail_access pmp_sail_priv] in Hscan.
    eapply sail_scalar_load_priority_fault_from_tables.
    + exact Hregions.
    + exact Hwidth.
    + exact Hbound.
    + exact Hvalid.
    + exact Hpma.
    + exact Hscan.
  - scalar_pmp_result_to Hscan AccLoad
      (pmp_check_loop (csr_pmp cs) PrivM (bv_unsigned pa) width AccLoad all_pmp_indices)
      (Some (pmp_sail_fault AccLoad)) Hallow.
    cbn [pmp_sail_access pmp_sail_priv pmp_sail_fault] in Hscan.
    destruct (sail_scalar_pma_check_matches_source cfg s false pa width
      Hregions Hwidth Hbound Hvalid) as [tpma Hma].
    rewrite Hpma in Hma. cbn in Hma.
    pose proof (scalar_register_run_embeds_into_physical bcfg
      (mkSailPhysicalMemory rom ram) _ _ _ _ _ _ Hma) as Hma'.
    eexists. eapply sail_scalar_pma_priority_fault_some; [exact Hma' | exact Hscan].
Qed.

Theorem sail_scalar_store_priority_fault_from_pmp_table cfg bcfg cs s mem pa width :
  Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s) ->
  0 < width <= 8 ->
  bv_unsigned pa + width < 2 ^ 64 ->
  paddr_valid pa = true ->
  pma_check_range cfg pa width AccStore false false = None ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA ST.Machine
      (ST.Physaddr pa) width false)
    (s, mem) (Values.Err (ST.E_SAMO_Access_Fault tt)) (s, mem) tr.
Proof.
  intros Hregions Hwidth Hbound Hvalid Hpma Hpmp Hlegal.
  destruct mem as [rom ram].
  destruct (sail_scalar_pmp_scan_from_table_on_board bcfg rom cs s ram pa width
    PrivM AccStore Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as [tpmp Hscan].
  destruct (pmp_check_loop (csr_pmp cs) PrivM (bv_unsigned pa) width
    AccStore all_pmp_indices) eqn:Hallow.
  - scalar_pmp_result_to Hscan AccStore
      (pmp_check_loop (csr_pmp cs) PrivM (bv_unsigned pa) width AccStore all_pmp_indices)
      (@None ST.ExceptionType) Hallow.
    cbn [pmp_sail_access pmp_sail_priv] in Hscan.
    eapply sail_scalar_store_priority_fault_from_tables.
    + exact Hregions.
    + exact Hwidth.
    + exact Hbound.
    + exact Hvalid.
    + exact Hpma.
    + exact Hscan.
  - scalar_pmp_result_to Hscan AccStore
      (pmp_check_loop (csr_pmp cs) PrivM (bv_unsigned pa) width AccStore all_pmp_indices)
      (Some (pmp_sail_fault AccStore)) Hallow.
    cbn [pmp_sail_access pmp_sail_priv pmp_sail_fault] in Hscan.
    destruct (sail_scalar_pma_check_matches_source cfg s true pa width
      Hregions Hwidth Hbound Hvalid) as [tpma Hma].
    rewrite Hpma in Hma. cbn in Hma.
    pose proof (scalar_register_run_embeds_into_physical bcfg
      (mkSailPhysicalMemory rom ram) _ _ _ _ _ _ Hma) as Hma'.
    eexists. eapply sail_scalar_pma_priority_fault_some; [exact Hma' | exact Hscan].
Qed.

(** At a Bare range boundary, the source scalar policy reports the original
    virtual/physical address and emits no data transactions.  Given the
    generated priority checker run for the same address and byte width, the
    checked Sail operation propagates that fault without adding events or
    changing the final state. The independent MAG result records Sail's
    alignment/splitting decision for the selected PMA. *)
Theorem bare_scalar_load_pma_range_pair cfg bcfg pma cs priv tlb sbuf va w
    s mem s' mem' tr :
  cfg_sail_scalar_access cfg = true ->
  is_aligned va w = false ->
  translation_active cs (effective_priv cs priv AccLoad) = false ->
  pma_check_range cfg va (width_bytes_Z w) AccLoad false false = None ->
  ST.PMA_misaligned_atomicity_granule_size_exp pma = 0 ->
  ST.PMAMisalignedExceptions_load_store
    (ST.PMA_misaligned_exceptions pma) = None ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA ST.Machine
      (ST.Physaddr va) (width_bytes_Z w) false)
    (s, mem) (Values.Err (ST.E_Load_Access_Fault tt)) (s', mem') tr ->
  load_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w []
    (LoadFault ExcLoadAccessFault va tlb) /\
  Sail.mag_pma_check pma (ST.Load ST.Data) (ST.Physaddr va) (width_bytes_Z w) =
    ST.returnM (Values.Ok
      (if Sail.is_aligned_paddr (ST.Physaddr va) (width_bytes_Z w)
       then (ST.CannotSplit, 0) else (ST.CanSplit, 0))) /\
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.checked_mem_read (ST.Load ST.Data) ST.PBMT_PMA ST.Machine
      (ST.Physaddr va) (width_bytes_Z w) false false false false)
    (s, mem) (Values.Err (ST.Physaddr va, ST.E_Load_Access_Fault tt))
    (s', mem') tr.
Proof.
  intros Hpolicy Hmisaligned Hbare Hpma Hgran Hexception Hcheck.
  split.
  - eapply bare_scalar_load_pma_fault; eassumption.
  - split.
    + eapply sail_mag_pma_check_scalar_data; [left; reflexivity| |assumption|assumption].
      unfold width_bytes_Z. destruct w; simpl; lia.
    + eapply sail_checked_scalar_load_pma_fault. exact Hcheck.
Qed.

Theorem bare_scalar_store_pma_range_pair cfg bcfg pma cs priv tlb sbuf va w
    bytes s mem s' mem' tr :
  cfg_sail_scalar_access cfg = true ->
  is_aligned va w = false ->
  translation_active cs (effective_priv cs priv AccStore) = false ->
  pma_check_range cfg va (width_bytes_Z w) AccStore false false = None ->
  ST.PMA_misaligned_atomicity_granule_size_exp pma = 0 ->
  ST.PMAMisalignedExceptions_load_store
    (ST.PMA_misaligned_exceptions pma) = None ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA ST.Machine
      (ST.Physaddr va) (width_bytes_Z w) false)
    (s, mem) (Values.Err (ST.E_SAMO_Access_Fault tt)) (s', mem') tr ->
  store_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w bytes []
    (StoreFault ExcStoreAccessFault va sbuf tlb) /\
  Sail.mag_pma_check pma (ST.Store ST.Data) (ST.Physaddr va) (width_bytes_Z w) =
    ST.returnM (Values.Ok
      (if Sail.is_aligned_paddr (ST.Physaddr va) (width_bytes_Z w)
       then (ST.CannotSplit, 0) else (ST.CanSplit, 0))) /\
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.mem_write_ea (ST.Physaddr va) (width_bytes_Z w) ST.Machine
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
    (s, mem) (Values.Err (ST.Physaddr va, ST.E_SAMO_Access_Fault tt))
    (s', mem') tr.
Proof.
  intros Hpolicy Hmisaligned Hbare Hpma Hgran Hexception Hcheck.
  split.
  - eapply bare_scalar_store_pma_fault; eassumption.
  - split.
    + eapply sail_mag_pma_check_scalar_data; [right; reflexivity| |assumption|assumption].
      unfold width_bytes_Z. destruct w; simpl; lia.
    + eapply sail_scalar_store_pma_fault. exact Hcheck.
Qed.

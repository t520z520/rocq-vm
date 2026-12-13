(** * Translated CLINT fragments rejected before a bus transaction *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintTranslatedStoreValueFaultFragment
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeNonstandardPhysical
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangePhysical
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeNonstandard ScalarAccessFaultAddress
  ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler ClockBridge PCBridge.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Lemma sail_translated_clint_store_announce_fault
    va pa fault width (data : mword (8 * width)) ai pre translated mem ttrans tea tpage :
  Sail.access_is_gva ai = false ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) width (ST.AccessInfo_eff_privilege ai)
    (ST.Store ST.Data) ST.PBMT_PMA false false false)
    (translated, mem) (Values.Err (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt))
    (translated, mem) tea ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tpage ->
  let address := scalar_fault_address va pa fault in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) address in
  exists trace,
    sail_run handle
      (Sail.translate_and_write_value (ST.Virtaddr va) width data
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros Hgva Htranslate Hea Hpage address ctx.
  pose proof (sail_scalar_fault_address_paged handle ai va pa fault (translated, mem) tpage Hpage) as Haddr.
  fold address in Haddr.
  assert (Hctx : Sail.mem_exception_context (ST.E_SAMO_Access_Fault tt) address ai = ctx).
  { exact (scalar_fault_mem_context false false address ai Hgva). }
  assert (Htrap : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) address ai)
    (translated, mem) (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated))
    (translated, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, sail_priv_reg, sail_pc.
    rewrite Hctx. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap as (ttrap & Htrap).
  exists (ttrans ++ tea ++ tpage ++ ttrap).
  exact (sail_translate_and_write_scalar_announce_fault handle va pa fault width data ai
    ST.PBMT_PMA tt (ST.E_SAMO_Access_Fault tt) address _
    (pre, mem) (translated, mem) (translated, mem) (translated, mem) (translated, mem)
    ttrans tea tpage ttrap Htranslate Hea Haddr Htrap).
Qed.

Theorem sail_clint_translated_nonstandard_store_rejected
    va pa len (data : mword (8 * Z.of_nat len)) ai cs priv sys pre translated ttrans tpage :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let width := Z.of_nat len in
  let eff := effective_priv cs priv AccStore in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  (1 <= len <= 8)%nat ->
  scalar_clint_window pa (Z.of_nat len) ->
  scalar_aligned_odd_range pa len = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tpage ->
  exists trace,
    sail_run handle
      (Sail.translate_and_write_value (ST.Virtaddr va) width data
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros mem width eff ctx Hlen Hrange Hodd Hpriv Hgva Hid Hregions Hpmp Hlegal Htranslate Hpage.
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa (translated, mem) tpage Hpage) as Haddr.
  assert (Hfaultaddr : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
  rewrite Hfaultaddr in Haddr.
  destruct (scalar_exact_board_clint_first_range_nonstandard_physical_store_fault pa len data cs eff sys translated
    Hlen Hrange Hodd Hregions Hpmp Hlegal Hid) as [(tea & Hea) | (tea & twrite & Hea & Hchecked)].
  - fold mem width eff in Hea. rewrite <- Hpriv in Hea.
    pose proof (sail_translated_clint_store_announce_fault va pa pa width data ai pre translated mem
      ttrans tea tpage Hgva Htranslate Hea Hpage) as Hrun.
    cbv zeta in Hrun. now rewrite Hfaultaddr in Hrun.
  - fold mem width eff in Hea, Hchecked. rewrite <- Hpriv in Hea, Hchecked.
    assert (Hwrite : sail_run handle
        (Sail.mem_write_value (ST.Physaddr pa) width data
          (ST.AccessInfo_eff_privilege ai) (ST.Store ST.Data) ST.PBMT_PMA false false false)
        (translated, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt))
        (translated, mem) (twrite ++ [])).
    { unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
      eapply sail_run_bind with (tr1 := twrite) (tr2 := []); [exact Hchecked|constructor]. }
    exact (sail_clint_translated_store_value_fault_fragment board va pa pa va width
      data ai pre translated translated mem mem ttrans tea (twrite ++ []) tpage
      Hgva Htranslate Hea Hwrite Haddr).
Qed.

Theorem sail_clint_translated_store_pmp_rejected
    va pa len denied (data : mword (8 * Z.of_nat len)) ai cs priv sys pre translated ttrans tpage :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let width := Z.of_nat len in
  let eff := effective_priv cs priv AccStore in
  let chunk := scalar_uniform_width pa len in
  let offset i := bv_add_Z pa (Z.of_nat i * width_bytes_Z chunk) in
  let address := scalar_fault_address va pa (offset denied) in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) address in
  (1 <= len <= 8)%nat ->
  scalar_clint_window pa (Z.of_nat len) ->
  scalar_aligned_odd_range pa len = false ->
  (denied < len / width_bytes chunk)%nat ->
  (forall i, (i < denied)%nat ->
    pmp_check (csr_pmp cs) eff (offset i) chunk AccStore = true) ->
  pmp_check (csr_pmp cs) eff (offset denied) chunk AccStore = false ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tpage ->
  exists trace,
    sail_run handle
      (Sail.translate_and_write_value (ST.Virtaddr va) width data
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros mem width eff chunk offset address ctx Hlen Hrange Hodd Hindex Hbefore Hafter
    Hpriv Hgva Hid Hregions Hpmp Hlegal Htranslate Hpage.
  destruct (scalar_exact_board_clint_first_range_store_pmp_ea pa len denied cs priv sys translated
    Hlen Hrange Hodd Hindex Hid Hregions Hpmp Hlegal Hbefore Hafter) as (tea & Hea).
  fold mem width eff in Hea. rewrite <- Hpriv in Hea.
  exact (sail_translated_clint_store_announce_fault va pa (offset denied) width data ai pre translated mem
    ttrans tea tpage Hgva Htranslate Hea Hpage).
Qed.

Local Lemma scalar_first_denied_uniform_checks offset chunk allowed start count fault :
  scalar_first_denied (map (fun i => (offset i, chunk, allowed i)) (seq start count)) = Some fault ->
  exists denied, (start <= denied < start + count)%nat /\ offset denied = fault /\
    allowed denied = false /\
    forall i, (start <= i < denied)%nat -> allowed i = true.
Proof.
  revert start.
  induction count as [|count IH]; intros start Hscan; cbn [seq map scalar_first_denied] in Hscan.
  - discriminate.
  - destruct (allowed start) eqn:Hfirst.
    + destruct (IH (S start) Hscan) as (denied & Hidx & Haddr & Hdeny & Hbefore).
      exists denied. split; [lia|]. split; [exact Haddr|]. split; [exact Hdeny|].
      intros i Hi. destruct (Nat.eq_dec i start) as [-> | Hne]; [exact Hfirst|].
      apply Hbefore. lia.
    + injection Hscan as <-. exists start.
      split; [lia|]. split; [reflexivity|]. split; [exact Hfirst|].
      intros i Hi. lia.
Qed.

Theorem sail_clint_translated_store_protection_fault
    va pa len fault (data : mword (8 * Z.of_nat len)) ai cs priv sys pre translated ttrans tpage :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let width := Z.of_nat len in
  let eff := effective_priv cs priv AccStore in
  let address := scalar_fault_address va pa fault in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) address in
  (1 <= len <= 8)%nat ->
  scalar_clint_window pa (Z.of_nat len) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_mmio_attrs) = Some fault ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tpage ->
  exists trace,
    sail_run handle
      (Sail.translate_and_write_value (ST.Virtaddr va) width data
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros mem width eff address ctx Hlen Hrange Hdenied Hpriv Hgva Hid Hregions Hpmp Hlegal Htranslate Hpage.
  destruct (scalar_aligned_odd_range pa len) eqn:Hodd.
  - assert (Hpa : fault = pa).
    { pose proof (scalar_clint_aligned_nonstandard_first_denied cs eff pa len AccStore
        ltac:(lia) Hodd) as Hfirst. rewrite Hfirst in Hdenied. now injection Hdenied. }
    subst fault. unfold ctx, address, scalar_fault_address.
    rewrite Z.sub_diag, bv_add_Z_0.
    exact (sail_clint_translated_nonstandard_store_rejected va pa len data ai cs priv sys
      pre translated ttrans tpage Hlen Hrange Hodd Hpriv Hgva Hid Hregions Hpmp Hlegal Htranslate Hpage).
  - unfold scalar_physical_checks in Hdenied. rewrite Hodd in Hdenied. cbn beta iota zeta in Hdenied.
    destruct (scalar_first_denied_uniform_checks _ _ _ _ _ _ Hdenied)
      as (denied & Hindex & Hfault & Hdeny & Hbefore).
    rewrite Nat2Z.inj_mul in Hfault, Hdeny.
    change (bv_add_Z pa (Z.of_nat denied * width_bytes_Z (scalar_uniform_width pa len)) = fault) in Hfault.
    subst fault. eapply sail_clint_translated_store_pmp_rejected; try eassumption; [lia|].
    intros i Hi. specialize (Hbefore i ltac:(lia)).
    now rewrite Nat2Z.inj_mul in Hbefore.
Qed.

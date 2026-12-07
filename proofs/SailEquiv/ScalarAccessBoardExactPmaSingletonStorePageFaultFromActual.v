(** * Extract the source page fault from a generated one virtual STORE fragment *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  MemComposition ScalarAccessPointerMask ScalarMstatusModePreservation ClockBridge PCBridge IrqEquivUpdateFull
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardClockSchedule ScalarAccessBoardControls ScalarAccessBoardSourceWalk ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaFetchReplay
  PmpEquiv HartStateEquiv FenceEquiv ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaSplitStoreWriteReflect
  ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardExactPmaSingletonStoreVirtualFaultReflect
  ScalarAccessBoardExactPmaSplitStoreVirtualFaultReflect ScalarAccessVirtualWrite
  ScalarAccessExecuteStore ScalarAccessStoreMacro ScalarAccessSourceGeometry
  ScalarAccessAlignedVirtualLoad ScalarAccessMisalignedRam ScalarAccessPaging
  Sv39EquivWalkBody Sv39EquivWalkRun ScalarAccessBoardExactPmaStoreFragmentErrorReflect
  ScalarAccessBoardExactPmaSplitStoreTranslationFaultReflect
  ScalarAccessBoardExactPmaObservedSplitStoreTranslationTrap
  ScalarAccessBoardExactPmaObservedStoreTrapEndpoints
  ScalarAccessBoardExactPmaMisalignedRamStoreEarlyFaultReplay ScalarAccessBoardExactPmaTwoFragmentRamStoreFaultReplay
  ScalarAccessBoardExactPmaObservedSplitStorePmpTrap ScalarAccessBoardExactPmaObservedSplitStorePmaTrap
  ScalarAccessBoardExactPmaRamRange ScalarAccessWriteRangeSource
  ScalarAccessBoardExactPmaMisalignedRamStorePmaFaultReplay ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmaFaultReplay
  ScalarAccessBoardExactPmaMisalignedRamStorePmpFaultReplay ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmpFaultReplay.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_singleton_store_page_fault_from_actual
    h s rom ram rs1 rs2 (imm : bv 12) w fault_priv reported fault_pc
    observed_target final trace :
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let width := width_bytes_Z w in
  let payload := scalar_store_payload w (read_xreg h rs2) in
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa width AccStore false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true) ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) width payload
      (ST.Store ST.Data) false false false)
    (s, mem) (Values.Err (ST.Trap (fault_priv, reported, fault_pc))) final trace ->
  sail_exception_outcome reported = HTrap false (exception_code ExcStorePageFault) observed_target ->
  exists walk,
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransFault ExcStorePageFault) /\
    bus_txns_step bus walk ram ram /\ observed_target = va.
Proof.
  intros mem cs priv eff va width payload Hranges Hentry Hcache Hpaging Hsatp Hcontrols
    Hlegal Hstatus Hpmm Hroute Hvirtual Hactual_label.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hwidth : Z.of_nat (width_bytes w) = width) by (destruct w; reflexivity).
  assert (Hlen : (1 <= width_bytes w <= 8)%nat) by (destruct w; cbv [width_bytes]; lia).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  destruct (scalar_exact_board_singleton_store_virtual_translation_fault_reflects 0x80000000
    h s rom ram rs1 imm w payload (ST.Trap (fault_priv, reported, fault_pc))
    final trace Hsize Hranges Hentry Hcache Hpaging Hsatp Hcontrols Hlegal Hstatus Hpmm Hvirtual)
    as (error & ti & ta & tw & tpre & tpaging & t_fragment & _ & _ & _ & Hresult & _ & _ & _
      & Hfragment & _ & Hphase).
  destruct Hphase as [Htranslation | Hphysical].
  - destruct Htranslation as (ctx & context & exc & walk & t_translate & t_trap &
      Htranslate & _ & Hwalk & _ & Hreported & Hlabel & _).
    assert (Hctx : ctx = reported) by congruence. subst ctx.
    rewrite Hactual_label in Hlabel. injection Hlabel as Hcode Htarget.
    assert (Hexc : exc = ExcStorePageFault) by (destruct exc; discriminate || reflexivity).
    subst exc. exists walk. exact (conj Htranslate (conj Hwalk Htarget)).
  - destruct Hphysical as (pa & pbmt & translated & t_translate & Htranslated).
    change (sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va)
      (Z.of_nat (width_bytes w)) payload (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err error) final t_fragment) in Hfragment.
    destruct (ScalarAccessBoardExactPmaObservedSplitStorePmpTrap.scalar_exact_board_classify_split_store_fragment_protection
      0x80000000 h s rom ram va (width_bytes w) ai payload pa pbmt translated t_translate
      error final t_fragment Hsize Hlen Hentry Hcache Hpaging Hsatp Hcontrols Hlegal
      eq_refl Hgva Htranslated Hfragment)
      as (pa' & tlb' & walk & regs & actual_translate & Hsource & Hwalk & _ & _ & _ & _ & _
        & [(ctx & target & Herr & _ & Hlabel & _) | (attrs & Hpma & Houtside)]).
    + pose proof (eq_trans
        (ScalarAccessBoardExactPmaObservedSplitStorePmpTrap.scalar_split_store_classified_reported_label
          _ _ _ _ _ _ _ _ Hresult Herr) Hlabel) as Hreport.
      rewrite Hactual_label in Hreport. discriminate Hreport.
    + destruct (Hroute pa' walk tlb' Hsource Hwalk) as [Hdenied | Hrange].
      * change (pma_check_range cfg pa' (Z.of_nat (width_bytes w)) AccStore false false = Some attrs) in Hpma.
        rewrite Hwidth, Hdenied in Hpma. discriminate Hpma.
      * pose proof (eq_trans (eq_sym Hrange) Houtside) as Hbad. discriminate Hbad.
Qed.

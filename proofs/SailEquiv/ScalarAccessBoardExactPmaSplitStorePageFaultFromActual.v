(** * Extract the source page fault from a generated split virtual STORE *)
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

Theorem scalar_exact_board_split_store_page_fault_from_actual
    h s rom ram rs1 rs2 (imm : bv 12) w first fault_priv reported fault_pc
    observed_target final trace :
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let width := width_bytes_Z w in
  let va_high := @add_vec_int 64 va first in
  let second := width - first in
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat second in
  let payload := scalar_store_payload w (read_xreg h rs2) in
  let low_bytes := firstn len_low (word_to_le_bytes w (read_xreg h rs2)) in
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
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
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len_low = true) ->
  (forall pa_low mid_tlb walk_low,
    let mid_ram := mem_write_bytes ram pa_low low_bytes in
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
    bus_txns_step bus walk_low ram ram ->
    forall pa walk tlb',
      translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk (TransOk pa tlb') ->
      bus_txns_step bus walk mid_ram mid_ram ->
      pma_check_range cfg pa second AccStore false false = None \/
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len_high = true) ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) width payload
      (ST.Store ST.Data) false false false)
    (s, mem) (Values.Err (ST.Trap (fault_priv, reported, fault_pc))) final trace ->
  sail_exception_outcome reported = HTrap false (exception_code ExcStorePageFault) observed_target ->
  exists data_tlb data_txns final_ram,
    store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w
      (word_to_le_bytes w (read_xreg h rs2)) data_txns
      (StoreFault ExcStorePageFault observed_target [] data_tlb) /\
    bus_txns_step bus data_txns ram final_ram.
Proof.
  intros mem cs priv eff va width va_high second len_low len_high payload low_bytes
    Hbounds Hsplit Hactive Hentry Hcache Hpaging Hsatp Hcontrols Hlegal Hstatus Hpmm
    Hroute_low Hroute_high Hvirtual Hactual_label.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hwidth_low : Z.of_nat len_low = first) by (unfold len_low; apply Z2Nat.id; lia).
  assert (Hwidth_high : Z.of_nat len_high = second) by (unfold len_high, second; apply Z2Nat.id; lia).
  assert (Hlen_low : (1 <= len_low <= 8)%nat).
  { split; apply Nat2Z.inj_le; rewrite Hwidth_low; lia. }
  assert (Hlen_high : (1 <= len_high <= 8)%nat).
  { split; apply Nat2Z.inj_le; rewrite Hwidth_high; unfold second; lia. }
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  set (low_piece := scalar_virtual_store_piece width payload 0 first).
  set (high_piece := scalar_virtual_store_piece width payload first second).
  assert (Hallow_low : forall stored low_final low_trace,
    sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
      (ST.Store ST.Data) ai false false false) (s, mem) (Values.Ok stored) low_final low_trace ->
    forall pa walk data_tlb,
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa data_tlb) ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa).
  { intros stored low_final low_trace _ pa walk data_tlb Hlow Hwalk.
    pose proof (Hroute_low pa walk data_tlb Hlow Hwalk) as Hrange.
    unfold sail_physical_byte_range in Hrange.
    apply bool_decide_eq_true_1 in Hrange as [Hbase _]. exact Hbase. }
  destruct (scalar_exact_board_split_store_virtual_translation_fault_reflects_with_low_success_route
    0x80000000 h s rom ram rs1 imm w first payload (ST.Trap (fault_priv, reported, fault_pc))
    final trace Hsize Hbounds Hsplit Hactive Hentry Hcache Hpaging Hsatp Hcontrols Hlegal
    Hstatus Hpmm Hallow_low Hvirtual)
    as (error & ti & ta & tw & tpre & tpaging & _ & _ & _ & Hresult & _ & _ & _ & Hphase).
  pose proof (scalar_store_payload_agrees w (read_xreg h rs2)) as Hbytes.
  fold width payload in Hbytes.
  destruct Hphase as [Hlow | [Hhigh | [Hphysical_low | Hphysical_high]]].
  - destruct Hlow as (ctx & exc & walk & tlow & _ & Hstore & Hwalk & _ & Hreported & Hlabel & _).
    assert (Hctx : ctx = reported) by congruence. subst ctx.
    rewrite Hactual_label in Hlabel. injection Hlabel as Hcode Htarget.
    assert (Hexc : exc = ExcStorePageFault) by (destruct exc; discriminate || reflexivity).
    subst exc observed_target. exists (hart_tlb h), walk, ram.
    split; [rewrite <- Hbytes; exact Hstore|exact Hwalk].
  - destruct Hhigh as (pa_low & mid_regs & mid_tlb & ctx & exc & walk_low & walk_high
      & tlow & thigh & _ & _ & _ & _ & _ & Hstore & Hbus & _ & Hreported & Hlabel & _).
    assert (Hctx : ctx = reported) by congruence. subst ctx.
    rewrite Hactual_label in Hlabel. injection Hlabel as Hcode Htarget.
    assert (Hexc : exc = ExcStorePageFault) by (destruct exc; discriminate || reflexivity).
    subst exc observed_target.
    unfold low_bytes. rewrite <- Hbytes.
    eexists mid_tlb, _, _. exact (conj Hstore Hbus).
  - destruct Hphysical_low as (pa & pbmt & translated & t_translate & tlow & Hlow_run & Htranslated & _).
    destruct (ScalarAccessBoardExactPmaSplitStoreTranslationFaultReflect.scalar_split_store_fragment_error_at_nat_width
      handle (ST.Virtaddr va) ai len_low first low_piece (s, mem) error final tlow
      Hwidth_low Hlow_run) as (low_payload & Hfragment).
    destruct (ScalarAccessBoardExactPmaObservedSplitStorePmpTrap.scalar_exact_board_classify_split_store_fragment_protection 0x80000000
      h s rom ram va len_low ai low_payload pa pbmt translated t_translate error final tlow
      Hsize Hlen_low Hentry Hcache Hpaging Hsatp Hcontrols Hlegal eq_refl Hgva Htranslated Hfragment)
      as (pa' & tlb' & walk & translated_regs & actual_translate & Hsource & Hwalk & _ & _ & _ & _ & _
        & [(ctx & target & Herr & _ & Hlabel & _) | (attrs & _ & Houtside)]).
    + pose proof (eq_trans
        (ScalarAccessBoardExactPmaObservedSplitStorePmpTrap.scalar_split_store_classified_reported_label _ _ _ _ _ _ _ _ Hresult Herr) Hlabel) as Hreport.
      rewrite Hactual_label in Hreport. discriminate Hreport.
    + pose proof (eq_trans (eq_sym (Hroute_low pa' walk tlb' Hsource Hwalk)) Houtside) as Hbad.
      discriminate Hbad.
  - destruct Hphysical_high as (pa_low & mid_regs & mid_tlb & walk_low & tlow & pa & pbmt &
      translated & t_translate & thigh & Hlow & Hwalk_low & _ & Hmid_rel & Hmid_cache & Hframe &
      _ & Hhigh_run & Htranslated & _).
    set (partial_ram := mem_write_bytes ram pa_low
      (firstn len_low (bv_to_little_endian width 8 (bv_unsigned payload)))).
    set (partial_mem := mkSailPhysicalMemory rom partial_ram).
    assert (Hpartial : partial_ram = mem_write_bytes ram pa_low low_bytes).
    { unfold partial_ram, low_bytes. rewrite <- Hbytes. reflexivity. }
    pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 s mid_regs
      Hframe Hcontrols) as Hmid_controls.
    destruct (ScalarAccessBoardExactPmaSplitStoreTranslationFaultReflect.scalar_split_store_fragment_error_at_nat_width
      handle (ST.Virtaddr va_high) ai len_high second high_piece (mid_regs, partial_mem) error final
      thigh Hwidth_high Hhigh_run) as (high_payload & Hfragment).
    destruct (ScalarAccessBoardExactPmaObservedSplitStorePmpTrap.scalar_exact_board_classify_split_store_fragment_protection 0x80000000
      (set_tlb h mid_tlb) mid_regs rom partial_ram va_high len_high ai high_payload pa pbmt
      translated t_translate error final thigh Hsize Hlen_high Hmid_rel Hmid_cache Hpaging Hsatp
      Hmid_controls Hlegal eq_refl Hgva Htranslated Hfragment)
      as (pa' & tlb' & walk_high & translated_regs & actual_translate & Hsource & Hwalk_high &
        _ & _ & _ & _ & _ & [(ctx & target & Herr & _ & Hlabel & _) | (attrs & Hpma & Houtside)]).
    + pose proof (eq_trans
        (ScalarAccessBoardExactPmaObservedSplitStorePmpTrap.scalar_split_store_classified_reported_label _ _ _ _ _ _ _ _ Hresult Herr) Hlabel) as Hreport.
      rewrite Hactual_label in Hreport. discriminate Hreport.
    + rewrite Hpartial in Hwalk_high.
      destruct (Hroute_high pa_low mid_tlb walk_low Hlow Hwalk_low pa' walk_high tlb' Hsource Hwalk_high)
        as [Hdenied | Hrange].
      * change (pma_check_range cfg pa' (Z.of_nat len_high) AccStore false false = Some attrs) in Hpma.
        rewrite Hwidth_high, Hdenied in Hpma. discriminate Hpma.
      * pose proof (eq_trans (eq_sym Hrange) Houtside) as Hbad. discriminate Hbad.
Qed.

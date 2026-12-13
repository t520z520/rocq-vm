(** * Close observed split STORE PMA or RAM PMP denial after actual translation *)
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
  ScalarAccessBoardClockSchedule ScalarAccessBoardSourceWalk ScalarAccessSourceRamTrace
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
  ScalarAccessBoardExactPmaObservedSplitStorePmpTrap ScalarAccessBoardExactPmaObservedSplitStorePmaTrap.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_split_store_protection_trap_boundary_from_virtual `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id) tlb ic first
    fetch_txns fetched t_fetch waiting final final_mem trace entry fault_priv reported fault_pc executed t_virtual :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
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
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let low_piece := scalar_virtual_store_piece width payload 0 first in
  let high_piece := scalar_virtual_store_piece width payload first second in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let low_bytes := firstn len_low bytes in
  let raw := encode_store w imm rs1 rs2 in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) ->
  translation_active cs eff = true ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (forall target,
    sail_exception_outcome reported = HTrap false (exception_code ExcStoreAccessFault) target ->
    let code := exception_code ExcStoreAccessFault in
    let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)) ->
  R_hart (set_tlb h tlb) entry ->
  R_scalar_direct_translation_cache tlb entry ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  scalar_pmm_disabled entry eff ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) width payload
      (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Err (ST.Trap (fault_priv, reported, fault_pc))) executed t_virtual ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  (exists htrap sys_final final_ram data_txns target retained_tlb,
    waiting = false /\
    final_mem = mkSailPhysicalMemory rom final_ram /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (sail_exception_outcome reported) (fetch_txns ++ data_txns)) htrap final_ram /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (sail_exception_outcome reported) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    sys_ram sys_final = final_ram /\ hart_icache htrap = ic /\ hart_tlb htrap = retained_tlb /\
    sail_exception_outcome reported = HTrap false (exception_code ExcStoreAccessFault) target) \/
  (exists exc fault_va walk tlb' fault_ram,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
      (StoreFault exc fault_va [] tlb') /\
    bus_txns_step bus walk ram fault_ram /\
    sail_exception_outcome reported = HTrap false (exception_code exc) fault_va) \/
  (exists pa tlb' walk,
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') /\
    bus_txns_step bus walk ram ram /\
    exists attrs, pma_check_range cfg pa first AccStore false false = Some attrs /\
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len_low = false) \/
  (exists pa_low mid_tlb walk_low pa_high tlb' walk_high,
    let mid_ram := mem_write_bytes ram pa_low low_bytes in
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
    bus_txns_step bus walk_low ram ram /\
    bus_txns_step bus (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)) ram mid_ram /\
    translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high tlb') /\
    bus_txns_step bus walk_high mid_ram mid_ram /\
    exists attrs, pma_check_range cfg pa_high second AccStore false false = Some attrs /\
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high len_high = false).
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va width va_high second
    len_low len_high payload ai low_piece high_piece bytes low_bytes raw
    Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal
    Hpmm Hbounds Hsplit Hactive Hepc Hsd Htrap Hentry Hcache Hcontrols Hpmm_entry Hroute Hvirtual Hactual.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hwidth_low : Z.of_nat len_low = first) by (unfold len_low; apply Z2Nat.id; lia).
  assert (Hwidth_high : Z.of_nat len_high = second) by (unfold len_high, second; apply Z2Nat.id; lia).
  assert (Hlen_low : (1 <= len_low <= 8)%nat) by (split; apply Nat2Z.inj_le; rewrite Hwidth_low; lia).
  assert (Hlen_high : (1 <= len_high <= 8)%nat).
  { split; apply Nat2Z.inj_le; rewrite Hwidth_high; unfold second; lia. }
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hplan).
  fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
  assert (Hsecond : (0 <? width - first) = true) by (apply Z.ltb_lt; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hmisalign : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate Hplan. }
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  set (data_hart := set_tlb h tlb).
  destruct (scalar_exact_board_split_store_virtual_translation_fault_reflects 0x80000000
    data_hart entry rom ram rs1 imm w first payload (ST.Trap (fault_priv, reported, fault_pc))
    executed t_virtual Hsize Hbounds Hsplit Hactive Hentry Hcache Hpaging Hsatp Hcontrols Hlegal
    Hstatus Hpmm_entry Hroute Hvirtual)
    as (error & ti & ta & tw & tpre & tpaging & _ & _ & _ & Hresult & _ & _ & _ & Hphase).
  pose proof (scalar_store_payload_agrees w (read_xreg h rs2)) as Hbytes.
  fold width payload in Hbytes.
  destruct Hphase as [Hlow | [Hhigh | [Hphysical_low | Hphysical_high]]].
  - right. left.
    destruct Hlow as (ctx & exc & walk & tlow & _ & Hstore & Hwalk & _ & Hreported & Hlabel & _).
    assert (Hctx : ctx = reported) by congruence. subst ctx.
    exists exc, va, walk, tlb, ram.
    split; [unfold bytes; rewrite <- Hbytes; exact Hstore|]. exact (conj Hwalk Hlabel).
  - right. left.
    destruct Hhigh as (pa_low & mid_regs & mid_tlb & ctx & exc & walk_low & walk_high
      & tlow & thigh & Hlow & Hwalk_low & Hdrain & Hhigh & Hwalk_high & Hstore & Hbus & _
      & Hreported & Hlabel & _).
    assert (Hctx : ctx = reported) by congruence. subst ctx.
    exists exc, va_high, (walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) ++ walk_high),
      mid_tlb, (mem_write_bytes ram pa_low low_bytes).
    unfold low_bytes, bytes.
    rewrite <- Hbytes.
    exact (conj Hstore (conj Hbus Hlabel)).
  - destruct Hphysical_low as (pa & pbmt & translated & t_translate & tlow & Hlow_run & Htranslated & _).
    destruct (ScalarAccessBoardExactPmaSplitStoreTranslationFaultReflect.scalar_split_store_fragment_error_at_nat_width
      handle (ST.Virtaddr va) ai len_low first low_piece (entry, mem) error executed tlow
      Hwidth_low Hlow_run) as (low_payload & Hfragment).
    destruct (ScalarAccessBoardExactPmaObservedSplitStorePmpTrap.scalar_exact_board_classify_split_store_fragment_protection 0x80000000
      data_hart entry rom ram va len_low ai low_payload pa pbmt translated t_translate
      error executed tlow Hsize Hlen_low Hentry Hcache Hpaging Hsatp Hcontrols Hlegal eq_refl Hgva
      Htranslated Hfragment)
      as (pa' & tlb' & walk & translated_regs & actual_translate & Hsource & Hwalk & _ & _ & _ & _ & _
        & [(ctx & target & Herr & Hend & Hlabel & [(Hpma & Htarget) | (fault & Hdenied & Htarget & Hrange)])
          | Hdevice]).
    + left.
      refine (scalar_exact_board_observed_split_store_pma_trap_boundary
        sys h s step_no w imm rs1 rs2 tlb ic first fetch_txns fetched t_fetch waiting final final_mem trace reported
        Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign
        Hbounds Hsplit Hactive Hepc Hsd Htrap _ Hactual).
      left. exists pa', tlb', walk. subst target.
      split; [exact Hsource|]. split; [exact Hwalk|]. split; [rewrite <- Hwidth_low; exact Hpma|].
      exact (eq_trans
        (ScalarAccessBoardExactPmaObservedSplitStorePmpTrap.scalar_split_store_classified_reported_label
          _ _ _ _ _ _ _ _ Hresult Herr) Hlabel).
    + left.
      refine (scalar_exact_board_observed_split_store_pmp_trap_boundary
        sys h s step_no w imm rs1 rs2 tlb ic first fetch_txns fetched t_fetch waiting final final_mem trace reported
        Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign
        Hbounds Hsplit Hactive Hepc Hsd Htrap _ Hactual).
      left. exists pa', fault, tlb', walk. subst target.
      split; [exact Hsource|]. split; [exact Hwalk|]. split; [exact Hrange|]. split; [exact Hdenied|].
      exact (eq_trans
        (ScalarAccessBoardExactPmaObservedSplitStorePmpTrap.scalar_split_store_classified_reported_label
          _ _ _ _ _ _ _ _ Hresult Herr) Hlabel).
    + right. right. left. exists pa', tlb', walk.
      split; [exact Hsource|]. split; [exact Hwalk|].
      rewrite <- Hwidth_low. exact Hdevice.
  - destruct Hphysical_high as (pa_low & mid_regs & mid_tlb & walk_low & tlow
      & pa & pbmt & translated & t_translate & thigh & Hlow & Hwalk_low & Hdrain
      & Hmid_rel & Hmid_cache & Hframe & Hlow_run & Hhigh_run & Htranslated & _).
    set (partial_ram := mem_write_bytes ram pa_low
      (firstn len_low (bv_to_little_endian width 8 (bv_unsigned payload)))).
    set (partial_mem := mkSailPhysicalMemory rom partial_ram).
    assert (Hpartial : partial_ram = mem_write_bytes ram pa_low low_bytes).
    { unfold partial_ram, low_bytes, bytes. rewrite <- Hbytes. reflexivity. }
    assert (Hdrain_source : bus_txns_step bus (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes))
      ram (mem_write_bytes ram pa_low low_bytes)).
    { unfold low_bytes, bytes. rewrite <- Hbytes. exact Hdrain. }
    pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 entry mid_regs
      Hframe Hcontrols) as Hmid_controls.
    destruct (ScalarAccessBoardExactPmaSplitStoreTranslationFaultReflect.scalar_split_store_fragment_error_at_nat_width
      handle (ST.Virtaddr va_high) ai len_high second high_piece (mid_regs, partial_mem) error executed
      thigh Hwidth_high Hhigh_run) as (high_payload & Hfragment).
    destruct (ScalarAccessBoardExactPmaObservedSplitStorePmpTrap.scalar_exact_board_classify_split_store_fragment_protection 0x80000000
      (set_tlb data_hart mid_tlb) mid_regs rom partial_ram va_high len_high ai high_payload pa pbmt translated
      t_translate error executed thigh Hsize Hlen_high Hmid_rel Hmid_cache Hpaging Hsatp
      Hmid_controls Hlegal eq_refl Hgva Htranslated Hfragment)
      as (pa' & tlb' & walk_high & translated_regs & actual_translate & Hsource & Hwalk_high & _ & _ & _ & _ & _
        & Hclassification).
    pose proof (eq_rect partial_ram (fun data_ram => bus_txns_step bus walk_high data_ram data_ram)
      Hwalk_high (mem_write_bytes ram pa_low low_bytes) Hpartial) as Hwalk_high_source.
    destruct Hclassification as [(ctx & target & Herr & Hend & Hlabel & Hreason) | Hdevice].
    + left.
      pose proof (eq_trans
        (ScalarAccessBoardExactPmaObservedSplitStorePmpTrap.scalar_split_store_classified_reported_label
          _ _ _ _ _ _ _ _ Hresult Herr) Hlabel) as Hreport.
      destruct (ScalarAccessBoardExactPmaObservedSplitStoreTranslationTrap.scalar_exact_board_reflected_store_low_write_permissions
        0x80000000 data_hart entry rom ram va len_low first ai low_piece pa_low mid_tlb walk_low _ tlow
        Hsize Hwidth_low Hlen_low Hentry Hcache Hpaging Hsatp Hcontrols Hlegal eq_refl
        Hroute Hlow Hwalk_low Hlow_run) as (Hallow & Hrange_low).
      destruct Hreason as [(Hpma & ->) | (fault & Hdenied & -> & Hrange)].
      * refine (scalar_exact_board_observed_split_store_pma_trap_boundary
          sys h s step_no w imm rs1 rs2 tlb ic first fetch_txns fetched t_fetch waiting final final_mem trace reported
          Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign
          Hbounds Hsplit Hactive Hepc Hsd Htrap _ Hactual).
        right. exists pa_low, mid_tlb, pa', tlb', walk_low, walk_high.
        split; [exact Hlow|]. split; [exact Hwalk_low|]. split; [exact Hsource|].
        split; [exact Hwalk_high_source|]. split; [exact Hallow|]. split; [exact Hrange_low|].
        split; [|exact Hreport].
        exact (eq_trans
          (eq_sym (f_equal (fun n => pma_check_range cfg pa' n AccStore false false) Hwidth_high))
          Hpma).
      * refine (scalar_exact_board_observed_split_store_pmp_trap_boundary
          sys h s step_no w imm rs1 rs2 tlb ic first fetch_txns fetched t_fetch waiting final final_mem trace reported
          Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign
          Hbounds Hsplit Hactive Hepc Hsd Htrap _ Hactual).
        right. exists pa_low, mid_tlb, pa', fault, tlb', walk_low, walk_high.
        split; [exact Hlow|]. split; [exact Hwalk_low|]. split; [exact Hsource|].
        split; [exact Hwalk_high_source|]. split; [exact Hallow|].
        split; [exact Hrange_low|]. split; [exact Hdenied|]. split; [exact Hrange|exact Hreport].
    + right. right. right. exists pa_low, mid_tlb, walk_low, pa', tlb', walk_high.
      split; [exact Hlow|]. split; [exact Hwalk_low|].
      split; [exact Hdrain_source|]. split; [exact Hsource|].
      split; [exact Hwalk_high_source|].
      rewrite <- Hwidth_high. exact Hdevice.
Qed.

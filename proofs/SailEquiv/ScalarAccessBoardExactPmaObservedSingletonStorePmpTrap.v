(** * Close a contained-RAM PMP denial in an observed misaligned singleton STORE *)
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
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan Sv39EquivWalkBody
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardClockSchedule ScalarAccessBoardSourceWalk ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaMisalignedRamStoreEarlyFaultReplay
  ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessSourceBoardMacro
  PmpEquiv HartStateEquiv ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaSplitStoreWriteReflect
  ScalarAccessBoardExactPmaSingletonStoreVirtualFaultReflect ScalarAccessVirtualWrite
  ScalarAccessExecuteStore ScalarAccessStoreMacro ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaSplitStoreVirtualFaultReflect ScalarAccessPaging
  ScalarAccessBoardExactPmaRamWriteErrorReflect ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaMisalignedRamStorePmpFaultReplay.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_singleton_store_pmp_trap_boundary_from_virtual `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id) tlb ic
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
  let payload := scalar_store_payload w (read_xreg h rs2) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let len := width_bytes w in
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
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)] ->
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
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) width payload
      (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Err (ST.Trap (fault_priv, reported, fault_pc))) executed t_virtual ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  (exists pa fault tlb' walk translated,
    let target := scalar_fault_address va pa fault in
    let htrap := apply_trap (set_icache (set_tlb h tlb') ic) false (exception_code ExcStoreAccessFault) target in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') /\
    bus_txns_step bus walk ram ram /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true /\
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = Some fault /\
    sail_exception_outcome reported = HTrap false (exception_code ExcStoreAccessFault) target /\
    executed = (translated, mem) /\
    waiting = false /\
    final_mem = mem /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (sail_exception_outcome reported) (fetch_txns ++ walk)) htrap ram /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (sail_exception_outcome reported) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final) \/
  (exists exc walk,
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc) /\
    bus_txns_step bus walk ram ram /\
    sail_exception_outcome reported = HTrap false (exception_code exc) va /\
    executed = (entry, mem)) \/
  (exists pa tlb' walk translated t_translate,
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') /\
    bus_txns_step bus walk ram ram /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = false /\
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      (entry, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) t_translate).
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va width payload ai len raw
    Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign Hranges
    Hepc Hsd Htrap Hentry Hcache Hcontrols Hpmm_entry Hvirtual Hactual.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hlen : (1 <= len <= 8)%nat) by (destruct w; cbv [len width_bytes]; lia).
  set (data_hart := set_tlb h tlb).
  destruct (scalar_exact_board_singleton_store_virtual_translation_fault_reflects 0x80000000
    data_hart entry rom ram rs1 imm w payload (ST.Trap (fault_priv, reported, fault_pc))
    executed t_virtual Hsize Hranges Hentry Hcache Hpaging Hsatp Hcontrols Hlegal
    Hstatus Hpmm_entry Hvirtual)
    as (error & ti & ta & tw & tpre & tpaging & t_fragment & _ & _ & _ & Hresult & _
      & _ & _ & Hfragment & _ & Hphase).
  destruct Hphase as [(ctx & original & exc & walk & t_translate & t_trap
    & Htranslate & _ & Hwalk & Hend & Hreported & Hlabel & _) |
    (actual_pa & pbmt & translated_state & t_translate & Htranslated)].
  - right. left.
    assert (Hctx : ctx = reported) by congruence. subst ctx.
    exists exc, walk. exact (conj Htranslate (conj Hwalk (conj Hlabel Hend))).
  - destruct (scalar_exact_board_translation_reflects 0x80000000 0 data_hart entry rom ram
      AccStore va (Values.Ok (actual_pa, pbmt, tt)) translated_state t_translate
      Hsize Hentry Hcache Hpaging Hsatp Hcontrols Hlegal Sv39PermStore Htranslated)
      as (walk & [pa tlb' | exc] & Htranslate & Hwalk & _ & Hmatch).
    2: { destruct Hmatch as (context & fault & Herror & _). discriminate Herror. }
    destruct Hmatch as (Hpa & Hmem & Htranslated_rel & _ & Hframe).
    injection Hpa as Hpa Hpbmt. subst actual_pa pbmt.
    destruct translated_state as [translated translated_mem].
    simpl in Hmem. subst translated_mem.
    destruct (sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len)
      eqn:Hrange.
    2: { right. right. exists pa, tlb', walk, translated, t_translate.
      exact (conj Htranslate (conj Hwalk (conj Hrange Htranslated))). }
    left.
    pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 entry translated
      Hframe Hcontrols) as Hcontrols'.
    destruct (sail_scalar_is_vmem_active_board board mem cs eff translated
      (scalar_paging_registers_from_hart (set_tlb data_hart tlb') translated eff
        Htranslated_rel Hpaging Hsatp)) as (t_page & Hpage).
    assert (Hgva : Sail.access_is_gva ai = false)
      by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
    destruct (scalar_exact_board_translated_ram_write_error_reflects 0x80000000 cs priv tlb tlb'
      entry translated rom ram va pa len ai payload walk t_translate t_page error executed t_fragment
      Hsize Hlen (scalar_exact_board_sv39_pma _ _ Hcontrols') (scalar_exact_board_sv39_htif _ _ Hcontrols')
      eq_refl Hgva (R_hart_pmp _ _ Htranslated_rel) Hlegal Hrange Htranslate Htranslated Hpage Hfragment)
      as (fault & Hdenied & _ & Herr & Hend).
    set (target := scalar_fault_address va pa fault).
    set (context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target).
    destruct (ScalarAccessBoardExactPmaSplitStoreVirtualFaultReflect.scalar_split_store_reported_trap
      (ST.register_lookup sail_priv_reg translated) context (sail_pc translated) va)
      as (offset_context & Hoffset & Hlabel_same).
    fold context in Herr.
    assert (Hreported : ST.Trap (fault_priv, reported, fault_pc) =
      ST.Trap (ST.register_lookup sail_priv_reg translated, offset_context, sail_pc translated)).
    { refine (eq_trans Hresult (eq_trans _ Hoffset)).
      exact (f_equal (fun value => Sail.with_excinst_offset value (ST.Virtaddr va)) Herr). }
    assert (Hctx : reported = offset_context) by congruence.
    assert (Hlabel : sail_exception_outcome reported = HTrap false (exception_code ExcStoreAccessFault) target).
    { rewrite Hctx, Hlabel_same. exact (scalar_address_exception_outcome _ _ _ ScalarAccessStore). }
    pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _
      (proj1 Hfetch) (proj1 (proj2 Hfetch))) as Hsafe.
    destruct (Htrap target Hlabel) as [Hmachine Hvec].
    assert (Hrange_width : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board)
      pa (Z.to_nat width) = true).
    { change (sail_physical_byte_range (vb_ram_base board) (vb_ram_size board)
        pa (Z.to_nat (Z.of_nat len)) = true). now rewrite Nat2Z.id. }
    assert (Hdenied_width : scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa (Z.to_nat width) pma_ram_attrs) = Some fault).
    { change (scalar_first_denied
        (scalar_physical_checks cs eff AccStore pa (Z.to_nat (Z.of_nat len)) pma_ram_attrs) = Some fault).
      now rewrite Nat2Z.id. }
    destruct (scalar_exact_board_misaligned_store_initial_pmp_fault_from_fetch
      sys h s step_no w imm rs1 rs2 tlb ic pa fault tlb' width fetch_txns walk fetched t_fetch
      Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign
      (or_intror (conj eq_refl Hranges)) Hrange_width Hdenied_width Htranslate Hwalk Hepc Hsd Hmachine Hvec)
      as (kfinal & ktrace & _ & Hsource & Hrun & Hobserve & Hclock & Hboundary').
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
      as (Hwaiting & Hend_regs & Hmem & Htrace).
    subst kfinal ktrace.
    exists pa, fault, tlb', walk, translated.
    split; [exact Htranslate|]. split; [exact Hwalk|]. split; [exact Hrange|].
    split; [exact Hdenied|]. split; [exact Hlabel|]. split; [exact Hend|].
    rewrite Hlabel, Hwaiting.
    exact (conj eq_refl (conj Hmem (conj Hsource (conj Hobserve (conj Hclock Hboundary'))))).
Qed.

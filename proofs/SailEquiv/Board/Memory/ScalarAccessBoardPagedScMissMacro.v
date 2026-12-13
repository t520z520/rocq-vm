(** * Clocked paged SC.D reservation-miss macro after a matched fetch *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv
  XRegBridge IrqEquivActive SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge
  FenceEquiv SeqMacroOutcome SeqMacro BoundaryOutcomeAgreement RamChunks BareFetch
  StoreBuffer TryStepSuccess ScalarAccessLoadState ActiveOpImm ScalarAccessActiveLoad
  ScalarAccessRetiredMacro ScalarAccessRetiredState ScalarAccessMacroObservation
  ScalarAccessPmaRangeComposition IrqEquivTimerProfile IrqEquivSourceMipBridge SigEquiv
  ScalarAccessUpdateMip ScalarAccessSampledNoIrq IrqEquivUpdateFull SailIrqUpdate MacroSchedule
  SailBoardInputs ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardControls ScalarAccessBoardSoftwareMip ScalarAccessBoardCachePostlude
  ScalarAccessBoardPostlude ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessFetchDataFrame
  ScalarAccessCounterGates MisaPreservation PrivEquiv_MretSretMacro LrScEquiv
  ScalarAccessBoardLrCheckedRead ScalarAccessBoardLrReservationState ScalarAccessBoardRamPma ScalarAccessBoardLrMacro
  ScalarAccessBoardAtomicGeometry PmpEquiv
  ScalarAccessPointerMask Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivAtomicPermission
  MachineRegisterEquiv
  ScalarAccessBoardPagedScMatch ScalarAccessBoardBareScMiss ScalarAccessBoardBareScMatch ScalarAccessBoardScRamPolicy ScalarAccessBoardScMissMacro
  ScalarAccessScSetup ScalarAccessBoardScVmemExec ScalarAccessBoardScVmemWrite
  ScalarAccessAtomicDirectTranslationCache.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardScRamEffects ScalarAccessBoardScWrite.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

(** The body premise is intended to be discharged by the cached generated
    translation theorem plus [sail_board_paged_sc_vmem_miss_w8]. The outer
    theorem supplies all clock, fetch, board, and source-step composition. *)
Theorem scalar_sail_board_paged_sc_miss_w8_macro_from_fetch `{FloatOps}
    ram_size sys h s step_no (raw : word32) (aq rl : bool) rd rs1 rs2 tlb' ic fetch_bus
    va pa :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let source_insn := I_SC AW8 aq rl rd rs1 rs2 in
  let sail_insn := ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1, 8, ST.Regidx rd) in
  let value := sail_sc_result_value false in
  let txns := fetch_bus in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_reserved := set_reservation h_read None in
  let h_write := write_xreg h_reserved rd value in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  translation_active cs eff = true ->
  is_aligned va W8 = true ->
  read_xreg h rs1 = va ->
  is_aligned pa W8 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W8 = true ->
  pmp_check (csr_pmp cs) eff pa W8 AccStore = true ->
  reservation_matches cfg (hart_reservation h) pa = false ->
  translate_addr_direct cfg cs tlb' priv AccStore va [] (TransOk pa tlb') ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus fetch_bus ram ram /\
    exists fetched trace decode_trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace) ->
  (forall body, R_hart h_read body -> scalar_board_controls_preserved s body ->
    R_scalar_direct_translation_cache tlb' body ->
    ST.register_lookup sail_reservation_addr_reg body = ST.register_lookup sail_reservation_addr_reg s ->
    exists trace, sail_run handle (Sail.execute sail_insn)
      (body, mem) Sail.RETIRE_SUCCESS
      (sail_xwrite (scalar_sail_set_reservation body None) rd value, mem) trace) ->
  Forall scalar_ram_load_store_success fetch_bus ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final /\
    R_sail_reservation (hart_reservation h_final) final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv eff source_insn sail_insn
    value txns h_read h_reserved h_write retired h_final sys_final Hsize Hboundary HS Hwait
    Hnone Hactive Halign_va Hva Halign Hrange Hpmp Hmiss Hsource_translation Hfetch Hexec
    Hfetch_success Hcy Hir.
  pose proof (scalar_sail_board_lrsc_w8_pma ram_size pa true Hsize Hrange) as Hpma.
  assert (Hsource :
    fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (Some source_insn) tlb' ic) ->
    hart_sbuf h = [] ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h
      (HRetired, HBus (fetch_bus ++ [])) retired).
  { intros Hsource_fetch Hbuffer.
    assert (Hread_aligned : is_aligned (read_xreg h rs1) W8 = true).
    { rewrite Hva. exact Halign_va. }
    assert (Hread_translation : translate_addr_direct cfg cs tlb' priv AccStore
      (read_xreg h rs1) [] (TransOk pa tlb')).
    { rewrite Hva. exact Hsource_translation. }
    unfold retired, h_write, value. rewrite sail_sc_fail_result_value.
    exact (@StepUsing_SC_Fail H translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h fetch_bus [] 4 raw tlb' ic
      AW8 aq rl rd rs1 rs2 pa tlb' pma_ram_attrs Hwait Hnone Hsource_fetch Hbuffer
      Hread_aligned Hread_translation Hpmp Hpma (or_intror Hmiss)). }
  assert (Hsuccess_txns : Forall scalar_ram_load_store_success (fetch_bus ++ [])).
  { now rewrite app_nil_r. }
  destruct (scalar_sail_board_atomic_macro_from_fetch ram_size sys h s step_no
    raw source_insn sail_insn rd value None tlb' ic fetch_bus [] ram
    Hsize Hboundary HS Hwait Hnone Hfetch
    (fun body Hb Hc Hcache Hres => Hexec body Hb Hc Hcache Hres)
    Hsource ltac:(constructor) Hsuccess_txns Hcy Hir)
    as (final & trace & Hmain & Hmacro & Hout & Hboard & Hrel & Hreservation).
  rewrite app_nil_r in Hmain.
  exists final, trace. exact (conj Hmain (conj Hmacro (conj Hout
    (conj Hboard (conj Hrel Hreservation))))).
Qed.

(** Fully prepared cached-hit miss macro: derive the body callback from the
    concrete direct TLB entry, actual generated translateAddr, physical access
    policy, and SC virtual-write miss run. *)
Theorem scalar_sail_board_paged_sc_miss_w8_cached_macro_from_fetch `{FloatOps}
    ram_size sys h s step_no (raw : word32) (aq rl : bool) rd rs1 rs2 tlb' ic fetch_bus e
    va pa :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let source_insn := I_SC AW8 aq rl rd rs1 rs2 in
  let sail_insn := ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1, 8, ST.Regidx rd) in
  let value := sail_sc_result_value false in
  let txns := fetch_bus in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_reserved := set_reservation h_read None in
  let h_write := write_xreg h_reserved rd value in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  tlb_direct_lookup tlb' (satp_asid (csr_satp cs)) va = Some e ->
  pte_check_perm cs eff AccStore (tlb_pte e) = true ->
  pa = pte_compose_paddr (tlb_level e) (tlb_pte e) va ->
  R_sail_reservation (hart_reservation h) s ->
  is_aligned va W8 = true ->
  read_xreg h rs1 = va ->
  is_aligned pa W8 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W8 = true ->
  pmp_check (csr_pmp cs) eff pa W8 AccStore = true ->
  reservation_matches cfg (hart_reservation h) pa = false ->
  translate_addr_direct cfg cs tlb' priv AccStore va [] (TransOk pa tlb') ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus fetch_bus ram ram /\
    exists fetched trace decode_trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace) ->
  Forall scalar_ram_load_store_success fetch_bus ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final /\
    R_sail_reservation (hart_reservation h_final) final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv eff source_insn sail_insn
    value txns h_read h_reserved h_write retired h_final sys_final
    Hsize Hboundary HS Hwait Hnone Hprofile Hsatp Hstatus Hpmm Hlegal Hactive Hcanonical
    Hlookup Hperm Hpa_comp Hreservation Halign_va Hva Halign Hrange Hpmp Hmiss Hsource_translation
    Hfetch Hfetch_success Hcy Hir.
  assert (Hnonmachine : eff <> PrivM).
  { intros Heff. unfold translation_active in Hactive. now rewrite Heff in Hactive. }
  assert (Hpriv : sv39_permission_priv eff (pmp_sail_priv eff)).
  { destruct eff; [constructor | constructor | contradiction]. }
  assert (Hbody : forall body, R_hart h_read body -> scalar_board_controls_preserved s body ->
    R_scalar_direct_translation_cache tlb' body ->
    ST.register_lookup sail_reservation_addr_reg body = ST.register_lookup sail_reservation_addr_reg s ->
    exists trace, sail_run handle (Sail.execute sail_insn)
      (body, mem) Sail.RETIRE_SUCCESS
      (sail_xwrite (scalar_sail_set_reservation body None) rd value, mem) trace).
  { intros body Hrelated Hcontrols Hcache Hres_reg.
    pose proof (scalar_paging_registers_from_hart h_read body eff Hrelated Hprofile Hsatp)
      as Hpaging_body.
    destruct (scalar_board_sv39_controls_frame s body Hcontrols
      (scalar_boundary_controls _ _ _ Hboundary)) as [Hpma_table Hhtif Hukte Hsse Hpbmte].
    pose proof Hpaging_body as Hpaging_body_parts.
    specialize (Hpaging_body_parts Hnonmachine).
    destruct Hpaging_body_parts as [_ [Hmisa_body [Hsxl _]]].
    assert (Hpmm_body : scalar_pmm_disabled body eff).
    { eapply scalar_board_controls_frame_pmm; eassumption. }
    destruct (scalar_sv39_cached_atomic_from_direct_translation_cache board cfg h_read body
      rom ram AccStore va (ST.StoreConditional (aq, rl, ST.Data)) (pmp_sail_priv eff) e
      Hrelated Hcache Hactive Hcanonical Hpriv (Sv39AtomicPermSC aq rl)
      Hmisa_body Hsxl (fun _ => Hukte) Hsse Hpbmte Hlookup Hperm)
      as (_ & _ & ttranslate & Htranslate & _).
    rewrite <- Hpa_comp in Htranslate.
    destruct (sail_board_sc_ram_phys_check_from_profile ram_size cs body rom ram pa AW8 eff
      aq rl ltac:(lia) Hrange Halign (R_hart_pmp _ _ Hrelated) Hlegal Hpmp Hpma_table)
      as [tpolicy Hpolicy].
    destruct (sail_aligned_atomic_virtual_geometry va AW8 Halign_va) as [Halign_virt Hsplit].
    destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
    pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs h_read body Hrelated)) as Hstatus_reg.
    assert (Hcur : ST.register_lookup (ST.R_Privilege ST.cur_privilege) body = pmp_sail_priv priv).
    { pose proof (R_hart_privilege h_read body Hrelated) as Hpriv_body.
      change (ST.register_lookup (ST.R_Privilege ST.cur_privilege) body = sail_privilege_of priv)
        in Hpriv_body. destruct priv; exact Hpriv_body. }
    destruct (sail_scalar_sc_pmlen_from_disabled_fields board body mem eff aq rl
      Hmisa_body Hpmm_body) as [tpmlen Hpmlen].
    destruct (sail_scalar_satp_mode_agrees reject_effects cs eff body Hpaging_body)
      as [tmode Hmode].
    pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board mem _ _ _ _ _ _ Hmode) as Hmode_physical.
    destruct (sail_scalar_sc_setup board h_read body mem cs priv aq rl rs1
      (Z_to_bv 12 0) W8 0 tpmlen _ tmode (R_hart_xregs _ _ Hrelated) Hstatus_reg Hcur
      Hmpv Hmpp Hpmlen eq_refl Hmode_physical) as (tinfo & taddr & Hinfo & Haddr).
    assert (Hzero : bv_add va (sext64 (Z_to_bv 12 0)) = va).
    { change (@add_vec_int 64 va 0 = va). apply ScalarAccessVirtualRead.add_addr_zero. }
    assert (Hread_hread : read_xreg h_read rs1 = read_xreg h rs1).
    { unfold h_read. reflexivity. }
    rewrite Hread_hread, Hva in Haddr.
    try replace (Sail.sign_extend' 64 (Z_to_bv 12 0)) with (Sail.zeros' 64) in Haddr
      by reflexivity.
    change (sail_run handle
      (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64)
        (ST.StoreConditional (aq, rl, ST.Data))
        {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
           ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} 8)
      (body, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr
        (bv_add va (sext64 (Z_to_bv 12 0))))) (body, mem) taddr) in Haddr.
    rewrite Hzero in Haddr.
    assert (Hreservation_body : R_sail_reservation (hart_reservation h_read) body).
    { unfold R_sail_reservation in *. cbn [h_read set_icache set_tlb] in *.
      rewrite Hres_reg. exact Hreservation. }
    destruct (sail_board_paged_sc_vmem_miss_w8 board h_read body mem va pa aq rl rs1
      (read_xreg h_read rs2) tinfo taddr ttranslate tpolicy
      ltac:(intros T e0 [regs memory]; reflexivity) Hpaging_body Hactive eq_refl
      Hreservation_body Hmiss Halign_virt Hsplit Htranslate Hinfo Haddr Hpolicy)
      as [tvmem Hvmem].
    destruct (sail_board_sc_miss_exec_w8 board h_read body mem aq rl rs1 rs2 rd tvmem
      Hrelated Hvmem) as (trace & Hexecute & _).
    now exists trace.
  }
  exact (scalar_sail_board_paged_sc_miss_w8_macro_from_fetch ram_size sys h s step_no
    raw aq rl rd rs1 rs2 tlb' ic fetch_bus va pa Hsize Hboundary HS Hwait Hnone Hactive
    Halign_va Hva Halign Hrange Hpmp Hmiss Hsource_translation Hfetch Hbody Hfetch_success Hcy Hir).
Qed.

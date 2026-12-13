(** * Clocked paged SC.D reservation-miss macro with an actual source walk *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge SeqMacroOutcome BoundaryOutcomeAgreement RamChunks
  MachineRegisterEquiv SailIrqUpdate
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls ScalarAccessBoardRamPma
  ScalarAccessSourceBoardMacro ScalarAccessBoardSourceWalk ScalarAccessSourceRamTrace
  ScalarAccessBoardLrMacro ScalarAccessBoardLrReservationState ScalarAccessBoardTranslationProfile
  ScalarAccessBoardPagedScWalkBody ScalarAccessBoardAtomicGeometry ScalarAccessDirectTranslationCache
  ScalarAccessPointerMask ScalarMstatusModePreservation Sv39EquivPmpScan
  Sv39Equiv PmpEquiv FenceEquiv XRegBridge LrScEquiv
  ScalarPagingProfilePreservation SatpModePreservation
  IrqEquivUpdateFull IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

(** The data-side page walk is retained in the source event and bus trace. The
    generated SC.D run fills the Sail TLB, checks the translated RAM address,
    and returns false without modifying RAM. *)
Theorem scalar_sail_board_paged_sc_miss_w8_walk_macro_from_fetch `{FloatOps}
    ram_size sys h s step_no (raw : word32) (aq rl : bool) rd rs1 rs2 tlb' tlb_data ic fetch_bus
    va pa data_walk :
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
  let data_bus := data_walk in
  let txns := fetch_bus ++ data_bus in
  let h_fetch := set_icache (set_tlb h tlb') ic in
  let h_read := set_icache (set_tlb h tlb_data) ic in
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
  is_aligned va W8 = true ->
  read_xreg h rs1 = va ->
  is_aligned pa W8 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W8 = true ->
  pmp_check (csr_pmp cs) eff pa W8 AccStore = true ->
  R_sail_reservation (hart_reservation h) s ->
  reservation_matches cfg (hart_reservation h) pa = false ->
  translate_addr_direct cfg cs tlb' priv AccStore va data_walk (TransOk pa tlb_data) ->
  bus_txns_step bus data_walk ram ram ->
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
  Forall scalar_ram_load_store_success data_walk ->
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
    value data_bus txns h_fetch h_read h_reserved h_write retired h_final sys_final
    Hsize Hboundary HS Hwait Hnone Hprofile Hsatp Hstatus Hpmm Hlegal Hactive Hcanonical
    Halign_va Hva Halign_pa Hrange Hpmp Hreservation Hmiss Hsource_translation Hdata_bus
    Hfetch_callback Hfetch_success Hdata_success Hcy Hir.
  assert (Hfetch_succeed : Forall (fun t : BusTxn => exists result, snd t = BusOk result) fetch_bus).
  { eapply Forall_impl with (P := scalar_ram_load_store_success).
    - intros t Ht. exact (proj2 Ht).
    - exact Hfetch_success. }
  assert (Hdata_succeed : Forall (fun t : BusTxn => exists result, snd t = BusOk result) data_bus).
  { unfold data_bus. eapply Forall_impl with (P := scalar_ram_load_store_success).
    - intros t Ht. exact (proj2 Ht).
    - exact Hdata_success. }
  assert (Htrace_success : Forall (fun t : BusTxn => exists result, snd t = BusOk result) txns).
  { unfold txns. now apply Forall_app. }
  assert (Hsource : fetch_instr_direct cfg h fetch_bus
      (FetchOk 4 raw (Some source_insn) tlb' ic) -> hart_sbuf h = [] ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h
      (HRetired, HBus txns) retired).
  { intros Hsource_fetch Hbuffer.
    assert (Hread_aligned : is_aligned (read_xreg h rs1) W8 = true).
    { rewrite Hva. exact Halign_va. }
    assert (Hread_translation : translate_addr_direct cfg cs tlb' priv AccStore
      (read_xreg h rs1) data_walk (TransOk pa tlb_data)).
    { rewrite Hva. exact Hsource_translation. }
    unfold txns, data_bus, retired, h_write, value.
    rewrite sail_sc_fail_result_value.
    exact (@StepUsing_SC_Fail H translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h fetch_bus data_walk 4 raw tlb'
      ic AW8 aq rl rd rs1 rs2 pa tlb_data pma_ram_attrs Hwait Hnone Hsource_fetch Hbuffer
      Hread_aligned Hread_translation Hpmp
      (scalar_sail_board_lrsc_w8_pma ram_size pa true Hsize Hrange)
      (or_intror Hmiss)). }
  assert (Hbody : forall body, R_hart h_fetch body -> scalar_board_controls_preserved s body ->
    R_scalar_direct_translation_cache tlb' body ->
    ST.register_lookup sail_reservation_addr_reg body = ST.register_lookup sail_reservation_addr_reg s ->
    exists translated trace,
      R_scalar_direct_translation_cache tlb_data translated /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body) /\
      sail_run handle (Sail.execute sail_insn) (body, mem) Sail.RETIRE_SUCCESS
        (sail_xwrite (scalar_sail_set_reservation translated None) rd value, mem) trace).
  { intros body Hrelated Hcontrols Hcache Hresreg.
    pose proof (scalar_board_sv39_controls_frame s body Hcontrols
      (scalar_boundary_controls _ _ _ Hboundary)) as Hcontrols_body.
    destruct Hcontrols_body as [Hpma_table Hhtif Hukte Hsse Hpbmte].
    assert (Hreservation_fetch : R_sail_reservation (hart_reservation h_fetch) s).
    { unfold h_fetch. simpl. exact Hreservation. }
    pose proof (sail_board_paged_sc_miss_body_from_source_walk ram_size h_fetch body s mem rom ram
      va pa aq rl rs1 rs2 rd tlb_data data_walk Hsize eq_refl Hrelated Hcontrols Hcache Hresreg
      Hreservation_fetch (scalar_boundary_controls _ _ _ Hboundary)
      Hprofile Hsatp Hstatus Hlegal Hpmm Hactive Hcanonical Halign_va Halign_pa Hva Hrange Hpmp
      Hmiss Hsource_translation Hdata_bus
      (scalar_sail_board_ram_pte_reads_paired ram_size 0 cs va body ram Hsize
        (R_hart_pmp _ _ Hrelated) Hlegal Hpma_table Hhtif)
      ) as Hbody_result.
    destruct Hbody_result as (translated & ttranslation & tpolicy & texecute & Hcache_data & Hrelated_data
          & Hres_data & Hframe & Htranslation & Hpolicy & Hexec).
    exists translated, texecute. split; [exact Hcache_data|].
    split; [exact Hframe|exact Hexec]. }
  eapply scalar_sail_board_atomic_macro_from_fetch_and_data_translation
    with (ram_final := ram) (reservation := None); eauto.
Qed.

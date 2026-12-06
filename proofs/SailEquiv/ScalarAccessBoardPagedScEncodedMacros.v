(** * RAM encoded SC.D wrappers for the cached paged macros *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv ScalarAccessBoardBoundary
  IrqEquivUpdateFull IrqEquivTimerProfile ClockBridge FenceEquiv SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro ScalarMstatusModePreservation
  ScalarAccessBoardControls ScalarAccessPointerMask ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan LrScEquiv
  BareFetch RamChunks MemComposition
  ScalarAccessBoardPagedScMatchMacro ScalarAccessBoardPagedScMissMacro
  ScalarAccessBoardPagedScEncodedFetch ScalarAccessScEncoding
  ScalarAccessBoardTranslationProfile ScalarAccessSourceRamTrace
  ScalarAccessDirectTranslationCache ScalarAccessBoardPagedFetchFromSource
  ScalarAccessBoardRamPma.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

(** Encoded reservation miss. The word in RAM supplies both the source SC.D
    instruction and the generated STORECON decode; its instruction fetch and
    its transaction prefix are derived from the concrete Sv39 walk and RAM
    halfword reads. *)
Theorem scalar_sail_board_paged_sc_miss_w8_cached_encoded_macro_from_source `{FloatOps}
    ram_size sys h s step_no (aq rl : bool) rd rs1 rs2 tlb' e va pa fetch_pa walk :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let raw := ram_word32 ram fetch_pa in
  let hi := bv_add_Z fetch_pa 2 in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) fetch_pa
    (ram_half ram fetch_pa)) hi (ram_half ram hi) in
  let fetch_bus := (walk ++ [ram_read_txn ram RFetch (fetch_pa, W2)]) ++
    [ram_read_txn ram RFetch (hi, W2)] in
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
  translation_active cs priv = true ->
  Z.rem (bv_unsigned (hart_pc h)) 4 = 0 ->
  raw = scalar_sc_d_word aq rl rs1 rs2 rd ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch (hart_pc h) walk
    (TransOk fetch_pa tlb') ->
  bus_txns_step bus walk ram ram ->
  range_contains (vb_ram_base board) (vb_ram_size board) fetch_pa W4 = true ->
  pmp_check (csr_pmp cs) priv fetch_pa W4 AccFetch = true ->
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
  intros board cfg irqs mtime rom ram raw hi ic fetch_bus s_irq handle mem bus cs priv eff
    source_insn sail_insn value txns h_read h_reserved h_write retired h_final sys_final
    Hsize Hboundary HS Hwait Hnone Hprofile Hsatp Hstatus Hpmm Hlegal Hactive Hcanonical
    Hlookup Hperm Hpa_comp Hreservation Halign_va Hva Halign Hrange Hpmp Hmiss Hdata_translation
    Hactive_fetch Hpc_even Hraw
    Hfetch_translation Hwalk Hfetch_range Hfetch_pmp Hcy Hir.
  assert (Hfetch : forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus fetch_bus ram ram /\
    exists fetched trace decode_trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> ST.R_vector_64_option_TLB_Entry ST.tlb ->
        ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace).
  { intros sampled Hsample Hcache Hsample_controls Hmisa.
    exact (scalar_sail_board_paged_sc_encoded_fetch_from_source ram_size h s rom ram
      fetch_pa tlb' walk aq rl rs1 rs2 rd Hsize
      (scalar_boundary_hart_related _ _ _ Hboundary)
      (scalar_boundary_direct_cache _ _ _ Hboundary) Hprofile Hsatp
      (scalar_boundary_controls _ _ _ Hboundary) Hlegal Hactive_fetch Hpc_even Hraw
      Hfetch_translation Hwalk Hfetch_range Hfetch_pmp
      sampled Hsample Hcache Hsample_controls Hmisa). }
  assert (Hfetch_success : Forall scalar_ram_load_store_success fetch_bus).
  { unfold fetch_bus. repeat rewrite Forall_app. repeat split;
      try (constructor; [apply scalar_ram_read_txn_success|constructor]).
    eapply scalar_direct_success_translation_load_store_trace; eassumption. }
  eapply scalar_sail_board_paged_sc_miss_w8_cached_macro_from_fetch; eauto.
Qed.

(** Encoded reservation match, with its one source RAM store appended after
    the instruction and page-walk transactions. *)
Theorem scalar_sail_board_paged_sc_match_w8_cached_encoded_macro_from_source `{FloatOps}
    ram_size sys h s step_no (aq rl : bool) rd rs1 rs2 tlb' e va pa fetch_pa walk :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let raw := ram_word32 ram fetch_pa in
  let hi := bv_add_Z fetch_pa 2 in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) fetch_pa
    (ram_half ram fetch_pa)) hi (ram_half ram hi) in
  let fetch_bus := (walk ++ [ram_read_txn ram RFetch (fetch_pa, W2)]) ++
    [ram_read_txn ram RFetch (hi, W2)] in
  let payload := read_xreg h rs2 in
  let transaction := (BusStore pa W8 payload, BusOk (Z_to_bv 64 0)) in
  let txns := fetch_bus ++ [transaction] in
  let ram_final := mem_write_bytes ram pa (word_to_le_bytes W8 payload) in
  let mem := mkSailPhysicalMemory rom ram in
  let mem_final := mkSailPhysicalMemory rom ram_final in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let source_insn := I_SC AW8 aq rl rd rs1 rs2 in
  let sail_insn := ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1, 8, ST.Regidx rd) in
  let value := sail_sc_result_value true in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_reserved := set_reservation h_read None in
  let h_write := write_xreg h_reserved rd value in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram_final) in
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
  reservation_matches cfg (hart_reservation h) pa = true ->
  translate_addr_direct cfg cs tlb' priv AccStore va [] (TransOk pa tlb') ->
  translation_active cs priv = true ->
  Z.rem (bv_unsigned (hart_pc h)) 4 = 0 ->
  raw = scalar_sc_d_word aq rl rs1 rs2 rd ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch (hart_pc h) walk
    (TransOk fetch_pa tlb') ->
  bus_txns_step bus walk ram ram ->
  range_contains (vb_ram_base board) (vb_ram_size board) fetch_pa W4 = true ->
  pmp_check (csr_pmp cs) priv fetch_pa W4 AccFetch = true ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram_final /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem_final trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final /\
    R_sail_reservation (hart_reservation h_final) final.
Proof.
  intros board cfg irqs mtime rom ram raw hi ic fetch_bus payload transaction txns ram_final
    mem mem_final s_irq handle bus cs priv eff source_insn sail_insn value h_read h_reserved
    h_write retired h_final sys_final Hsize Hboundary HS Hwait Hnone Hprofile Hsatp Hstatus
    Hpmm Hlegal Hactive Hcanonical Hlookup Hperm Hpa_comp Hreservation Halign_va Hva Halign Hrange
    Hpmp Hmatch Hdata_translation
    Hactive_fetch Hpc_even Hraw Hfetch_translation Hwalk Hfetch_range Hfetch_pmp Hcy Hir.
  assert (Hfetch : forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus fetch_bus ram ram /\
    exists fetched trace decode_trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> ST.R_vector_64_option_TLB_Entry ST.tlb ->
        ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace).
  { intros sampled Hsample Hcache Hsample_controls Hmisa.
    exact (scalar_sail_board_paged_sc_encoded_fetch_from_source ram_size h s rom ram
      fetch_pa tlb' walk aq rl rs1 rs2 rd Hsize
      (scalar_boundary_hart_related _ _ _ Hboundary)
      (scalar_boundary_direct_cache _ _ _ Hboundary) Hprofile Hsatp
      (scalar_boundary_controls _ _ _ Hboundary) Hlegal Hactive_fetch Hpc_even Hraw
      Hfetch_translation Hwalk Hfetch_range Hfetch_pmp
      sampled Hsample Hcache Hsample_controls Hmisa). }
  assert (Hfetch_success : Forall scalar_ram_load_store_success fetch_bus).
  { unfold fetch_bus. repeat rewrite Forall_app. repeat split;
      try (constructor; [apply scalar_ram_read_txn_success|constructor]).
    eapply scalar_direct_success_translation_load_store_trace; eassumption. }
  eapply scalar_sail_board_paged_sc_match_w8_cached_macro_from_fetch; eauto.
Qed.

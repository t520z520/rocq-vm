(** * SRET fetched through separately translated instruction halfwords *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPostlude
  PCBridge ClockBridge HartStateEquiv ScalarAccessBoardReturn ScalarAccessBoardSplitFetch
  ScalarAccessBoardBoundary ScalarAccessBoardControls ScalarAccessBoardBoundaryComposition
  ScalarAccessUpdateMip ScalarAccessDirectTranslationCache ScalarPagingProfilePreservation
  SatpModePreservation Sv39EquivPmpScan ScalarAccessSourceRamTrace
  ScalarAccessBoardTranslationProfile ScalarAccessBoardCachePostlude
  ScalarAccessSourceBoardMacro IrqEquivTimerProfile IrqEquivUpdateFull
  PrivEquiv_MretSretMacro PrivEquiv_MretSret ScalarAccessReturnBody
  SeqMacroOutcome BoundaryOutcomeAgreement SailPhysicalBus SailScalarPhysicalBus FenceEquiv BareFetch RamChunks JumpAlignment.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_split_sret_macro `{FloatOps}
    ram_size sys h s step_no pa1 pa2 tlb1 tlb2 low_walk high_walk :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let pc := hart_pc h in
  let raw := bv_concat 32 (ram_half ram pa2) (ram_half ram pa1) in
  let fetch_bus := (low_walk ++ [ram_read_txn ram RFetch (pa1, W2)]) ++
      (high_walk ++ [ram_read_txn ram RFetch (pa2, W2)]) in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pa1 (ram_half ram pa1))
      pa2 (ram_half ram pa2) in
  let return_hart := scalar_return_hart (set_icache (set_tlb h tlb2) ic) true in
  let h_final := set_csr return_hart (bump_counters true (hart_csr return_hart)) in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled sampled ->
  is_compressed (ram_half ram pa1) = false ->
  raw = Z_to_bv 32 0x10200073 ->
  hart_priv h = PrivS /\ bv_bit (csr_mstatus cs) mstatus_TSR_bit = false ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc low_walk (TransOk pa1 tlb1) ->
  translate_addr_direct cfg cs tlb1 priv AccFetch (bv_add_Z pc 2) high_walk (TransOk pa2 tlb2) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) low_walk ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) high_walk ram ram ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa1 W2 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa2 W2 = true ->
  pmp_check (csr_pmp cs) priv pa1 W2 AccFetch = true ->
  pmp_check (csr_pmp cs) priv pa2 W2 AccFetch = true ->
  bv_bit (csr_misa cs) 18 = true ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  epc_aligned (csr_misa cs) (csr_sepc cs) ->
  (forall p, Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq) p = ('b"0")) ->
  (forall p, Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq) p = ('b"0")) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation HRetired fetch_bus) h_final ram /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s (mkSailPhysicalMemory rom ram) false final (mkSailPhysicalMemory rom ram) trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) step_no false
      s (mkSailPhysicalMemory rom ram) false trace HRetired /\
    sail_pc final = hart_pc return_hart /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime ram rom cs priv pc raw fetch_bus s_irq sampled ic
    return_hart h_final sys_final Hsize Hboundary HS Hwait Hpending Hpaging Hsatp Hlegal
    Halign HC Hbase Hraw Hpriv Htranslate_lo Htranslate_hi Hwalk_lo Hwalk_hi
    Hrange1 Hrange2 Hpmp1 Hpmp2 Hmisa Hsd Hsepc
    Hmcycle_filter Hminstret_filter.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdevices Hcache Hcontrols Hsoftware].
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s
    (mkSailPhysicalMemory rom ram) Hrel HS Hdevices Hsoftware)
    as (tirq & Hirq & Hirq_rel & Hmip & Hmask).
  assert (Hsample : R_hart h sampled).
  { exact (R_hart_sample_retirement h s_irq Hirq_rel). }
  assert (Hsample_cache : R_scalar_direct_translation_cache (hart_tlb h) sampled).
  { apply (scalar_direct_cache_lookup_frame (hart_tlb h) s); [|exact Hcache].
    unfold sampled. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  pose proof (scalar_board_controls_through_irq_sample s) as Hsample_controls_frame.
  assert (Hsample_controls : scalar_board_sv39_controls sampled).
  { exact (scalar_board_sv39_controls_frame s sampled Hsample_controls_frame Hcontrols). }
  assert (Hraw_return : raw = scalar_return_raw true).
  { unfold scalar_return_raw. exact Hraw. }
  assert (Hdecode : decode32 raw = Some I_SRet).
  { rewrite Hraw_return. exact (scalar_return_decode_source true). }
  destruct (scalar_sail_board_split_fetch_from_source ram_size 0 h sampled rom ram
      pa1 pa2 tlb1 tlb2 low_walk high_walk Hsize Hsample Hsample_cache Hpaging Hsatp
      Hsample_controls Hlegal Halign HC Hbase Htranslate_lo Htranslate_hi
      Hwalk_lo Hwalk_hi Hrange1 Hrange2 Hpmp1 Hpmp2)
    as (Hsource_fetch & Hfetch_bus & fetched & tf & Hfetch & Hfetched_hart & Hfetched_cache & Hframe).
  change (fetch_instr_direct cfg h fetch_bus
      (FetchOk 4 raw (decode32 raw) tlb2 ic)) in Hsource_fetch.
  change (sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (sampled, mkSailPhysicalMemory rom ram) (ST.F_Base raw)
      (fetched, mkSailPhysicalMemory rom ram) tf) in Hfetch.
  rewrite Hdecode in Hsource_fetch.
  rewrite Hraw_return in Hfetch.
  assert (Hfetch_success : Forall scalar_ram_load_store_success fetch_bus).
  { unfold fetch_bus. repeat rewrite Forall_app. repeat split;
      try (constructor; [apply scalar_ram_read_txn_success|constructor]).
    all: eapply scalar_direct_success_translation_load_store_trace; eassumption. }
  assert (Hmatched :
      sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
        (sampled, mkSailPhysicalMemory rom ram) (ST.F_Base (scalar_return_raw true))
        (fetched, mkSailPhysicalMemory rom ram) tf /\
      R_scalar_direct_translation_cache tlb2 fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
        ST.register_lookup r sampled)).
  { split; [exact Hfetch|]. split; [exact Hfetched_cache|exact Hframe]. }
  assert (Hboundary : R_scalar_board_boundary sys h s) by (constructor; assumption).
  destruct (scalar_sail_board_return_macro_from_fetch ram_size sys h s step_no true
    tlb2 ic raw fetch_bus fetched tf Hboundary HS Hwait Hpending Hraw_return Hsource_fetch
    Hfetch_bus Hfetch_success Hmatched ltac:(discriminate)
    ltac:(intros _; split; [now right|]; split; [exact Hmisa|now split])
    Hmcycle_filter Hminstret_filter)
    as (final & trace & Hmain & Hmacro & Houtcome & Hpc & Hexec & Hboundary_final & _).
  exists final, trace.
  exact (conj Hmain (conj Hmacro (conj Houtcome (conj Hpc (conj Hexec Hboundary_final))))).
Qed.

(** * Actual WFI entry after source Sv39 translation and RAM fetch *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv FenceEquiv ClockBridge SeqMacroOutcome BoundaryOutcomeAgreement
  RamChunks BareFetch IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardPagedFetchFromSource
  ScalarAccessBoardWfiFromFetch ScalarAccessDirectTranslationCache ScalarAccessBoardTranslationProfile WfiBoundary WfiEquiv_ActiveBody
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_paged_wfi_entry_macro `{FloatOps} ram_size sys h s step_no
    pa tlb' walk :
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
  let raw := ram_word32 ram pa in
  let hi := bv_add_Z pa 2 in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pa (ram_half ram pa))
    hi (ram_half ram hi) in
  let txns := (walk ++ [ram_read_txn ram RFetch (pa, W2)]) ++ [ram_read_txn ram RFetch (hi, W2)] in
  let h_final := enter_wfi cfg (set_icache (set_tlb h tlb') ic) 4 in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  translation_active cs priv = true ->
  Z.rem (bv_unsigned (hart_pc h)) 4 = 0 ->
  raw = wfi_base_word ->
  hart_priv h = PrivM \/ hart_priv h = PrivS ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch (hart_pc h) walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W4 = true ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HWfiEntered txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem true final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem true trace HWfiEntered /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final /\
    R_wfi_boundary h_final final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv raw hi ic txns h_final
    sys_final Hsize Hboundary Hpaging Hsatp HS Hwait Hnone Hlegal Hactive Halign
    Hraw Hpriv Htrans Hwalk Hrange Hpmp Hcycle.
  assert (Hword : bv_extract 0 2 raw = Z_to_bv 2 3).
  { rewrite Hraw. apply bv_eq. vm_compute. reflexivity. }
  assert (Hdecode : decode32 raw = Some I_WFI).
  { rewrite Hraw. vm_compute. reflexivity. }
  assert (Hfetch_callback : forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 wfi_base_word (Some I_WFI) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched tr,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base wfi_base_word) (fetched, mem) tr /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)).
  { intros sampled Hhart Hcache Hcontrols.
    destruct (scalar_sail_board_paged_fetch32_from_source ram_size 0 h sampled rom ram pa tlb' walk
      Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hactive Halign Hword Htrans Hwalk Hrange Hpmp)
      as (Hsource & Hbus & fetched & tf & Hfetch & _ & Hcache' & Hframe).
    change (fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb' ic)) in Hsource.
    change (sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) tf)
      in Hfetch.
    rewrite Hdecode, Hraw in Hsource. rewrite Hraw in Hfetch.
    split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, tf. split; [exact Hfetch|]. now split. }
  assert (Htrace : Forall scalar_ram_load_store_success txns).
  { unfold txns. repeat rewrite Forall_app. repeat split;
      try (constructor; [apply scalar_ram_read_txn_success|constructor]).
    eapply scalar_direct_success_translation_load_store_trace; eassumption. }
  destruct (scalar_sail_board_wfi_entry_macro_from_fetch ram_size sys h s step_no tlb' ic txns
    Hsize Hboundary HS Hwait Hnone Hpriv Hfetch_callback Htrace Hcycle)
    as (final & trace & Hmain & Hmacro & Houtcome & Hexec & Hboundary_final & Hwaiting & _).
  exists final, trace.
  exact (conj Hmain (conj Hmacro (conj Houtcome (conj Hexec (conj Hboundary_final Hwaiting))))).
Qed.

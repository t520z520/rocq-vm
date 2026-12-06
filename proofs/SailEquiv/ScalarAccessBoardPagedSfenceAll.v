(** * Actual Sv39 RAM fetch of SFENCE.VMA x0, x0 *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge FenceEquiv
  SeqMacroOutcome BoundaryOutcomeAgreement RamChunks BareFetch IrqEquivTimerProfile
  IrqEquivUpdateFull ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardPagedFetchFromSource
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ScalarAccessBoardSfenceAll ScalarAccessSfenceAllDecode.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_paged_sfence_all_macro `{FloatOps} ram_size sys h s step_no pa tlb' walk :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let pc := hart_pc h in
  let hi := bv_add_Z pa 2 in
  let txns := (walk ++ [ram_read_txn ram RFetch (pa, W2)]) ++ [ram_read_txn ram RFetch (hi, W2)] in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pa (ram_half ram pa))
    hi (ram_half ram hi) in
  let h_read := set_icache (set_tlb h ∅) ic in
  let h_final := set_sbuf (retire_to h_read (bv_add_Z pc 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_sfence_allowed h ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  translation_active (hart_csr h) (hart_priv h) = true ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  ram_word32 ram pa = scalar_sfence_all_word ->
  translate_addr_direct cfg (hart_csr h) (hart_tlb h) (hart_priv h) AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W4 = true ->
  pmp_check (csr_pmp (hart_csr h)) (hart_priv h) pa W4 AccFetch = true ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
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
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime rom ram pc hi txns s_irq handle mem bus ic h_read h_final
    sys_final Hsize Hboundary HS Hwait Hnone Hallowed Hprofile Hsatp Hactive Halign Hraw Htranslate Hwalk Hrange Hpmp
    Hlegal Hcycle Hretire.
  assert (Hfetch_low : bv_extract 0 2 (ram_word32 ram pa) = Z_to_bv 2 3).
  { rewrite Hraw. apply bv_eq. vm_compute. reflexivity. }
  assert (Hfetch_op : forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 scalar_sfence_all_word (Some scalar_sfence_all_source) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched tr,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base scalar_sfence_all_word) (fetched, mem) tr /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)).
  { intros sampled Hsample Hcache Hcontrols.
    destruct (scalar_sail_board_paged_fetch32_from_source ram_size 0 h sampled rom ram pa tlb' walk
      Hsize Hsample Hcache Hprofile Hsatp Hcontrols Hlegal Hactive Halign Hfetch_low
      Htranslate Hwalk Hrange Hpmp)
      as (Hsource_fetch & Hbus & fetched & tf & Hfetch & _ & Hcache' & Hframe).
    change (fetch_instr_direct cfg h txns (FetchOk 4 (ram_word32 ram pa)
      (decode32 (ram_word32 ram pa)) tlb' ic)) in Hsource_fetch.
    change (sail_run handle (Sail.fetch tt) (sampled, mem)
      (ST.F_Base (ram_word32 ram pa)) (fetched, mem) tf) in Hfetch.
    rewrite Hraw, scalar_sfence_all_decode_source in Hsource_fetch. rewrite Hraw in Hfetch.
    split; [exact Hsource_fetch |]. split; [exact Hbus |].
    exists fetched, tf. split; [exact Hfetch |]. now split. }
  assert (Hdecode : forall fetched,
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode scalar_sfence_all_word)
      fetched scalar_sfence_all_sail fetched trace).
  { intros fetched Hmisa. apply sail_scalar_sfence_all_decode_runs. now rewrite Hmisa. }
  assert (Hram_trace : Forall scalar_ram_load_store_success txns).
  { unfold txns. repeat rewrite Forall_app. repeat split;
      try (constructor; [apply scalar_ram_read_txn_success|constructor]).
    eapply scalar_direct_success_translation_load_store_trace; eassumption. }
  destruct (scalar_sail_board_sfence_all_macro_from_fetch ram_size sys h s step_no
    tlb' ic txns Hboundary HS Hwait Hnone Hallowed Hdecode Hfetch_op
    Hram_trace Hcycle Hretire)
    as (final & trace & Hmain & Hmacro & Houtcome & Hexec & Hboundary_final & _).
  exists final, trace. exact (conj Hmain (conj Hmacro (conj Houtcome (conj Hexec Hboundary_final)))).
Qed.

(** * Bare RAM instruction fetch wrapper for MRET and SRET *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPostlude
  PCBridge ClockBridge HartStateEquiv ScalarAccessBoardReturn ScalarAccessBoardBareFetch
  ScalarAccessBoardBoundary ScalarAccessBoardControls ScalarAccessBoardBoundaryComposition
  ScalarAccessUpdateMip ScalarAccessDirectTranslationCache ScalarPagingProfilePreservation
  SatpModePreservation Sv39EquivPmpScan ScalarAccessSourceRamTrace
  ScalarAccessBoardTranslationProfile ScalarAccessBoardCachePostlude ScalarAccessBootPma
  ScalarAccessSourceBoardMacro IrqEquivTimerProfile IrqEquivUpdateFull
  PrivEquiv_MretSretMacro PrivEquiv_MretSret ScalarAccessReturnBody
  SeqMacroOutcome BoundaryOutcomeAgreement SailPhysicalBus SailScalarPhysicalBus FenceEquiv BareFetch RamChunks.

Import ListNotations.
Open Scope Z_scope.

(** Fetch the actual 32-bit MRET/SRET word from RAM in Bare mode, then feed
    that fetch and its generated Sail run to the board return macro theorem. *)
Theorem scalar_sail_board_return_macro_bare `{FloatOps}
    ram_size sys h s step_no (sret : bool) :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let raw := ram_word32 ram pc in
  let fetch_bus := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (hi, W2)] in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let tlb := hart_tlb h in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pc (ram_half ram pc))
    hi (ram_half ram hi) in
  let return_hart := scalar_return_hart (set_icache (set_tlb h tlb) ic) sret in
  let h_final := set_csr return_hart (bump_counters true (hart_csr return_hart)) in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  4 <= ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  translation_active (hart_csr h) (hart_priv h) = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  raw = scalar_return_raw sret ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp (hart_csr h)) (hart_priv h) pc W4 AccFetch = true ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  (sret = false ->
    hart_priv h = PrivM /\
    bv_extract 11 2 (csr_mstatus (hart_csr h)) <> Z_to_bv 2 2 /\
    bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
    bv_bit (csr_misa (hart_csr h)) 20 = true /\
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) /\
    epc_aligned (csr_misa (hart_csr h)) (csr_mepc (hart_csr h))) ->
  (sret = true ->
    (hart_priv h = PrivM \/
      (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit = false)) /\
    bv_bit (csr_misa (hart_csr h)) 18 = true /\
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) /\
    epc_aligned (csr_misa (hart_csr h)) (csr_sepc (hart_csr h))) ->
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
  intros board cfg irqs mtime ram rom pc hi raw fetch_bus s_irq sampled tlb ic
    return_hart h_final sys_final Hsize Hboundary HS Hwait Hpending Hpaging Hsatp
    Hbare Halign Hraw Hrange Hpmp Hlegal Hmret Hsret Hmcycle_filter Hminstret_filter.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdevices Hcache Hcontrols Hsoftware].
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s
    (mkSailPhysicalMemory rom ram) Hrel HS Hdevices Hsoftware)
    as (tirq & Hirq & Hirq_rel & Hmip & Hmask).
  assert (Hsample : R_hart h sampled).
  { apply R_hart_sample_retirement with (s := s_irq).
    exact Hirq_rel. }
  assert (Hsample_cache : R_scalar_direct_translation_cache tlb sampled).
  { apply (scalar_direct_cache_lookup_frame tlb s); [|exact Hcache].
    unfold sampled. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hsample_controls : scalar_board_sv39_controls sampled).
  { pose proof (scalar_board_controls_through_irq_sample s) as Hsample_frame.
    exact (scalar_board_sv39_controls_frame s sampled Hsample_frame Hcontrols). }
  assert (Htable : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) sampled =
      sail_rva20s64_pma_regions).
  { apply scalar_board_sv39_pma. exact Hsample_controls. }
  assert (Hhtif : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) sampled = None).
  { apply scalar_board_sv39_htif. exact Hsample_controls. }
  assert (Hword_low : bv_extract 0 2 raw = Z_to_bv 2 3).
  { rewrite Hraw. destruct sret; apply bv_eq; vm_compute; reflexivity. }
  destruct (scalar_sail_board_bare_fetch32 ram_size 0 h sampled rom ram
      ltac:(lia) Hsample
      (scalar_paging_registers_from_hart h sampled (hart_priv h) Hsample Hpaging Hsatp)
      Hbare Halign Hword_low Hrange Hpmp Hlegal Htable Hhtif)
    as (Hsource_fetch & Hfetch_bus & tf & Hfetch).
  change (fetch_instr_direct cfg h fetch_bus
      (FetchOk 4 raw (decode32 raw) tlb ic)) in Hsource_fetch.
  rewrite Hraw, scalar_return_decode_source in Hsource_fetch.
  change (sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (sampled, mkSailPhysicalMemory rom ram) (ST.F_Base raw)
      (sampled, mkSailPhysicalMemory rom ram) tf) in Hfetch.
  rewrite Hraw in Hfetch.
  assert (Hfetch_success : Forall scalar_ram_load_store_success fetch_bus).
  { unfold fetch_bus. repeat (constructor; [apply scalar_ram_read_txn_success|]). constructor. }
  assert (Hmatched :
      sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
        (sampled, mkSailPhysicalMemory rom ram) (ST.F_Base (scalar_return_raw sret))
        (sampled, mkSailPhysicalMemory rom ram) tf /\
      R_scalar_direct_translation_cache tlb sampled /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r sampled =
        ST.register_lookup r sampled)).
  { split; [exact Hfetch|]. split; [exact Hsample_cache|intros; reflexivity]. }
  assert (Hboundary : R_scalar_board_boundary sys h s) by (constructor; assumption).
  destruct (scalar_sail_board_return_macro_from_fetch ram_size sys h s step_no sret
    tlb ic raw fetch_bus sampled tf Hboundary HS Hwait Hpending Hraw
    ltac:(now rewrite Hraw) Hfetch_bus Hfetch_success Hmatched Hmret Hsret Hmcycle_filter Hminstret_filter)
    as (final & trace & Hmain & Hmacro & Houtcome & Hpc & Hexec & Hboundary_final & _).
  exists final, trace.
  exact (conj Hmain (conj Hmacro (conj Houtcome (conj Hpc (conj Hexec Hboundary_final))))).
Qed.

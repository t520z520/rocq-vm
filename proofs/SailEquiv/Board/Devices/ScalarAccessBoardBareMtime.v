(** * Bare CLINT mtime load from an actual RAM instruction fetch *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPostlude
  PCBridge ClockBridge HartStateEquiv MisaPreservation ScalarAccessBoardMtimeFromFetch
  ScalarAccessBoardBareFetch ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro
  ScalarAccessUpdateMip SailBoardInputs ScalarAccessBoardControls ScalarAccessBoardBoundary
  ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude ScalarAccessPaging ScalarPagingProfilePreservation
  SatpModePreservation Sv39EquivPmpScan MemComposition BareFetch FenceEquiv
  ScalarAccessBoardTranslationProfile ScalarAccessBoardBoundaryComposition ScalarAccessBootPma ScalarMstatusModePreservation
  ScalarAccessPointerMask IrqEquivTimerProfile IrqEquivUpdateFull
  SeqMacroOutcome BoundaryOutcomeAgreement SailPhysicalBus SailScalarPhysicalBus RamChunks PrivEquiv_MretSretMacro.

Import ListNotations.
Open Scope Z_scope.

Local Definition mtime_address : paddr := Z_to_bv 64 0x0200BFF8.

Local Lemma mtime_load_instruction_low_bits imm rs rd :
  bv_extract 0 2 (encode_load W8 true imm rs rd) = Z_to_bv 2 3.
Proof.
  pose proof (f_equal (bv_extract 0 2) (encode_load_opcode W8 true imm rs rd)) as Hlow.
  rewrite MemComposition.bv_extract_extract in Hlow by lia. exact Hlow.
Qed.

Theorem scalar_sail_board_bare_mtime_load_macro `{FloatOps} ram_size sys h s
    step_no (imm : mword 12) (rs rd : reg_id) :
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
  let txn := (BusLoad mtime_address W8 RData, BusOk mtime) in
  let h_read := set_icache (set_tlb h tlb) ic in
  let bytes := word_to_le_bytes W8 mtime in
  let value := le_bytes_to_sext64 W8 bytes in
  let h_final := set_sbuf (retire_to (write_xreg h_read rd value) (bv_add_Z pc 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  4 <= ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  translation_active (hart_csr h) (hart_priv h) = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  raw = encode_load W8 true imm rs rd ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp (hart_csr h)) (hart_priv h) pc W4 AccFetch = true ->
  scalar_mstatus_mode_legal (csr_mstatus (hart_csr h)) ->
  scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccLoad) ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  bv_add (read_xreg h rs) (sext64 imm) = mtime_address ->
  effective_priv (hart_csr h) (hart_priv h) AccLoad = PrivM ->
  pmp_check (csr_pmp (hart_csr h)) PrivM mtime_address W8 AccLoad = true ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (bus_route_step board (MasterHart 0)) h sys
      (mkHartMacroObservation HRetired (fetch_bus ++ [txn])) h_final sys /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s (mkSailPhysicalMemory rom ram) false final (mkSailPhysicalMemory rom ram) trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) step_no false
      s (mkSailPhysicalMemory rom ram) false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime ram rom pc hi raw fetch_bus s_irq sampled tlb ic txn h_read
    bytes value h_final sys_final Hsize Hboundary HS Hhartid Hwait Hpending Hpaging Hsatp Hbare
    Hpc Hword Hfetch_range Hfetch_pmp Hstatus Hpmm Hlegal Hva Hmachine Hdata_pmp Hcycle Hretire.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware].
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s
    (mkSailPhysicalMemory rom ram) Hrel HS Hdev Hsoftware)
    as (tirq & Hirq & Hirq_rel & Hmip & Hmask).
  set (sample := sample_retirement_state s_irq).
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  assert (Hsample_cache : R_scalar_direct_translation_cache (hart_tlb h) sample).
  { apply (scalar_direct_cache_lookup_frame (hart_tlb h) s); [|exact Hcache].
    unfold sample. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  pose proof (scalar_board_controls_through_irq_sample s) as Hsample_frame.
  assert (Hsample_controls : scalar_board_sv39_controls sample).
  { exact (scalar_board_sv39_controls_frame s sample Hsample_frame Hcontrols). }
  assert (Htable_sample : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) sample =
      sail_rva20s64_pma_regions).
  { apply scalar_board_sv39_pma. exact Hsample_controls. }
  assert (Hhtif_sample : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) sample = None).
  { apply scalar_board_sv39_htif. exact Hsample_controls. }
  assert (Hword_low : bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3).
  { change (bv_extract 0 2 raw = Z_to_bv 2 3).
    now rewrite Hword, mtime_load_instruction_low_bits. }
  destruct (scalar_sail_board_bare_fetch32 ram_size 0 h sample rom ram ltac:(lia) Hsample
    (scalar_paging_registers_from_hart h sample (hart_priv h) Hsample Hpaging Hsatp)
    Hbare Hpc Hword_low
    Hfetch_range Hfetch_pmp Hlegal Htable_sample Hhtif_sample)
    as (Hsource_fetch & Hfetch_bus & tf & Hfetch).
  change (fetch_instr_direct cfg h fetch_bus
    (FetchOk 4 raw (decode32 raw) tlb ic)) in Hsource_fetch.
  rewrite Hword, vm_decode_load in Hsource_fetch by reflexivity.
  change (sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
    (sample, mkSailPhysicalMemory rom ram) (ST.F_Base raw)
    (sample, mkSailPhysicalMemory rom ram) tf) in Hfetch.
  rewrite Hword in Hfetch.
  assert (Hfetch_success : Forall scalar_ram_load_store_success fetch_bus).
  { unfold fetch_bus. repeat (constructor; [apply scalar_ram_read_txn_success|]). constructor. }
  assert (Hrequests : scalar_ram_macro_requests board fetch_bus).
  { exact (scalar_successful_ram_transactions_routable board fetch_bus ram ram
      Hfetch_success Hfetch_bus). }
  assert (Hrange : Forall (fun req => req_in_range 0x80000000 ram_size (fst req) = true) fetch_bus).
  { eapply Forall_impl; [|exact Hrequests].
    intros [req resp] [Hreq _]. exact Hreq. }
  assert (Hroute0 : bus_txns_step (bus_route_step board (MasterHart 0)) fetch_bus sys
      (scalar_source_board_ram sys ram)).
  { exact (scalar_sail_board_ram_trace_routes ram_size fetch_bus sys ram Hsingle Hrequests Hfetch_bus). }
  assert (Hroute : bus_txns_step (bus_route_step board (MasterHart 0)) fetch_bus sys sys).
  { assert (Hcommit : scalar_source_board_ram sys ram = sys).
    { destruct sys. reflexivity. }
    now rewrite Hcommit in Hroute0. }
  assert (Hmatch : exists fetched tr,
      sail_run (sail_scalar_physical_effects board) (Sail.fetch tt) (sample,
        mkSailPhysicalMemory rom ram) (ST.F_Base (encode_load W8 true imm rs rd))
        (fetched, mkSailPhysicalMemory rom ram) tr /\
      R_scalar_direct_translation_cache tlb fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sample)).
  { exists sample, tf. split; [exact Hfetch|]. split; [exact Hsample_cache|].
    intros; reflexivity. }
  eapply scalar_sail_board_mtime_load_macro_from_fetch with
    (fetch_bus := fetch_bus) (raw := encode_load W8 true imm rs rd)
    (imm := imm) (rs := rs) (rd := rd) (tlb := tlb) (ic := ic).
  - constructor; assumption.
  - exact HS.
  - exact Hwait.
  - exact Hpending.
  - exact Hsource_fetch.
  - exact Hrange.
  - exact Hroute.
  - exact Hmatch.
  - exact Hhartid.
  - exact Hva.
  - exact Hmachine.
  - exact Hstatus.
  - exact Hpaging.
  - exact Hsatp.
  - exact Hpmm.
  - exact Hlegal.
  - now rewrite Hmachine.
  - exact Hcycle.
  - exact Hretire.
Qed.

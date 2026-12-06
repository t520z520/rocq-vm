(** * Bare SC.D reservation-miss retirement after a matched instruction fetch *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv XRegBridge IrqEquivActive
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge FenceEquiv
  SeqMacroOutcome SeqMacro BoundaryOutcomeAgreement RamChunks BareFetch StoreBuffer
  TryStepSuccess ScalarAccessLoadState ActiveOpImm
  ScalarAccessActiveLoad ScalarAccessRetiredMacro ScalarAccessRetiredState
  ScalarAccessMacroObservation ScalarAccessPmaRangeComposition
  IrqEquivTimerProfile IrqEquivSourceMipBridge SigEquiv ScalarAccessUpdateMip ScalarAccessSampledNoIrq
  IrqEquivUpdateFull SailIrqUpdate MacroSchedule SailBoardInputs
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls
  ScalarAccessBoardSoftwareMip ScalarAccessBoardCachePostlude ScalarAccessBoardPostlude
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessFetchDataFrame ScalarAccessCounterGates MisaPreservation PrivEquiv_MretSretMacro
  LrScEquiv ScalarAccessBoardLrCheckedRead ScalarAccessBoardLrReservationState
  ScalarAccessBoardRamPma ScalarAccessBoardLrMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_bare_sc_miss_w8_macro_from_fetch `{FloatOps} ram_size sys h s step_no
    (raw : word32) (aq rl : bool) rd rs1 rs2 tlb' ic fetch_bus :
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
  let source_insn := I_SC AW8 aq rl rd rs1 rs2 in
  let sail_insn := ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1, 8, ST.Regidx rd) in
  let pa := read_xreg h rs1 in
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
  translation_active cs (effective_priv cs priv AccStore) = false ->
  is_aligned pa W8 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W8 = true ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa W8 AccStore = true ->
  reservation_matches cfg (hart_reservation h) pa = false ->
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
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv source_insn sail_insn
    pa value txns h_read h_reserved h_write retired h_final sys_final
    Hsize Hboundary HS Hwait Hnone Hbare Halign Hrange Hpmp Hmiss
    Hfetch Hexec Hsuccess Hcy Hir.
  pose proof (scalar_sail_board_lrsc_w8_pma ram_size pa true Hsize Hrange) as Hpma.
  assert (Hsource :
    fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (Some source_insn) tlb' ic) ->
    hart_sbuf h = [] ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired).
  { intros Hsource_fetch Hbuffer.
    unfold txns at 1. rewrite <- (app_nil_r fetch_bus).
    unfold retired, h_write, value. rewrite sail_sc_fail_result_value.
    exact (@StepUsing_SC_Fail H translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h fetch_bus [] 4 raw tlb' ic
      AW8 aq rl rd rs1 rs2 pa tlb' pma_ram_attrs Hwait Hnone Hsource_fetch Hbuffer
      Halign (TransDirect_Bare cfg cs tlb' priv AccStore pa Hbare) Hpmp Hpma (or_intror Hmiss)). }
  assert (Hsuccess' : Forall scalar_ram_load_store_success (fetch_bus ++ [])).
  { now rewrite app_nil_r. }
  destruct (scalar_sail_board_atomic_macro_from_fetch ram_size sys h s step_no
    raw source_insn sail_insn rd value None tlb' ic fetch_bus [] ram
    Hsize Hboundary HS Hwait Hnone Hfetch (fun body Hb Hc _ Hr => Hexec body Hb Hc Hr)
    ltac:(now rewrite app_nil_r) ltac:(constructor) Hsuccess' Hcy Hir)
    as (final & trace & Hmain & Hmacro & Hout & Hboard & Hrel & Hreservation).
  rewrite app_nil_r in Hmain.
  exists final, trace. exact (conj Hmain (conj Hmacro (conj Hout (conj Hboard (conj Hrel Hreservation))))).
Qed.

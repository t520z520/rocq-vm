(** * Paged integer writeback with the actual board fetch and clock *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv XRegBridge IrqEquivActive
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge FenceEquiv
  SeqMacroOutcome SeqMacro BoundaryOutcomeAgreement RamChunks BareFetch StoreBuffer
  TryStepSuccess ScalarAccessLoadState
  ScalarAccessActiveLoad ScalarAccessRetiredMacro ScalarAccessRetiredState
  ScalarAccessMacroObservation ScalarAccessPmaRangeComposition
  IrqEquivTimerProfile ScalarAccessUpdateMip ScalarAccessSampledNoIrq
  IrqEquivUpdateFull SailIrqUpdate MacroSchedule SailBoardInputs
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls
  ScalarAccessBoardSoftwareMip ScalarAccessBoardCachePostlude ScalarAccessBoardPostlude
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardPagedFetchFromSource
  ScalarAccessAlignedLoadFrameMacro ScalarAccessCounterGates MisaPreservation PrivEquiv_MretSretMacro
  ScalarAccessBoardIntWrite ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_paged_int_write_macro `{FloatOps} ram_size sys h s step_no
    (source_insn : Instr) (sail_insn : ST.instruction) rd value pa tlb' walk :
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
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_write := write_xreg h_read rd value in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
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
  bv_extract 0 2 raw = Z_to_bv 2 3 ->
  decode32 raw = Some source_insn ->
  (forall fetched,
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched sail_insn fetched trace) ->
  (forall body, R_xregs h body ->
    exists trace, sail_run (with_registers reject_effects) (Sail.execute sail_insn)
      body Sail.RETIRE_SUCCESS (sail_xwrite body rd value) trace) ->
  (fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired) ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch (hart_pc h) walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W4 = true ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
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
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv raw hi ic txns h_read h_write
    retired h_final sys_final Hsize Hboundary Hpaging Hsatp HS Hwait Hnone Hlegal Hactive Halign
    Hword Hvm_decode Hsail_decode Hexecute_opcode Hsource_step Htrans Hwalk Hrange Hpmp Hcy Hir.
  eapply (scalar_sail_board_int_write_macro_from_fetch ram_size sys h s step_no 4 raw
    source_insn sail_insn (ST.F_Base raw) rd value tlb' ic txns Hboundary HS Hwait Hnone);
    try eassumption.
  - intros sampled Hhart Hcache Hcontrols _.
    destruct (scalar_sail_board_paged_fetch32_from_source ram_size 0 h sampled rom ram pa tlb' walk
      Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hactive Halign Hword Htrans Hwalk Hrange Hpmp)
      as (Hsource & Hbus & fetched & tf & Hfetch & _ & Hcache' & Hframe).
    change (fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb' ic)) in Hsource.
    rewrite Hvm_decode in Hsource. split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, tf. split; [exact Hfetch|]. now split.
  - intros sampled fetched result td tf te _ Hmisa Hlanding Hdispatch Hfetch Hexec.
    exact (scalar_sail_base_write_active board mem s sampled fetched result step_no raw sail_insn
      td tf te Hsail_decode Hmisa Hlanding Hdispatch Hfetch Hexec).
  - unfold txns. repeat rewrite Forall_app. repeat split;
      try (constructor; [apply scalar_ram_read_txn_success|constructor]).
    eapply scalar_direct_success_translation_load_store_trace; eassumption.
Qed.

(** * Routed source schedule for a compressed FSD width fault at SIG *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome ScalarAccessSourceFpStoreFault
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultSource.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  ScalarAccessBoardExactPmaFetchTotal HartStateEquiv ScalarAccessUpdateMip
  ScalarAccessBoardExactPmaObservedRvcFpRoutedStoreFault ScalarAccessActiveRvcInversion
  RvcAddiComposition ScalarAccessBoardExactPmaHalfFetch SailScalarPhysicalBus
  BoundaryOutcomeAgreement ScalarAccessRvcFpEnabledDecode.
From RocqVMProofs.SailEquiv Require Import JumpAlignment ScalarAccessFpStoreExecution ClockBridge PCBridge.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition rvc_sig_board := sail_rva20s64_board_config 0x80000000.
Local Definition rvc_sig_cfg := board_to_platform_cfg rvc_sig_board 0.
Local Definition rvc_sig_bus := bus_route_step rvc_sig_board (MasterHart 0).

(** This adapter uses the fetch length emitted by C.FSD/C.FSDSP. It can be
    composed with the RVC observed active-step inversion to obtain the Sail
    macro observation for the same routed transaction schedule. *)
Theorem scalar_source_rvc_fsd_sig_width_fault_schedule `{FloatOps}
    h initial after_fetch final irqs mtime rs src (imm : bv 12) half
    fetch_txns walk tlb_fetch tlb_data ic :
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let source := read_freg h src in
  let value := le_bytes_to_word64 (word_to_le_bytes W8 source) in
  let txn := (BusStore scalar_board_sig_version_write_pa_focused W8 value, BusFault) in
  let buffered := set_sbuf (set_icache (set_tlb h tlb_data) ic) [] in
  let trapped := apply_trap buffered false (exception_code ExcStoreAccessFault) va in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_sbuf h = [] ->
  fp_enabled (hart_csr h) = true ->
  decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) ->
  fetch_instr_using translate_addr_direct rvc_sig_cfg h fetch_txns
    (FetchOk 2 (zext32 half) (Some (I_FStore Fp64 rs src (sext64 imm))) tlb_fetch ic) ->
  is_aligned va W8 = true ->
  translate_addr_direct rvc_sig_cfg (hart_csr h) tlb_fetch (hart_priv h) AccStore va walk
    (TransOk scalar_board_sig_version_write_pa_focused tlb_data) ->
  pmp_check (csr_pmp (hart_csr h))
    (effective_priv (hart_csr h) (hart_priv h) AccStore)
    scalar_board_sig_version_write_pa_focused W8 AccStore = true ->
  bus_txns_step (ram_bus_step (vb_ram_base rvc_sig_board) (vb_ram_size rvc_sig_board))
    walk (sys_ram after_fetch) (sys_ram after_fetch) ->
  scalar_source_single_hart after_fetch ->
  bus_txns_step rvc_sig_bus fetch_txns initial after_fetch ->
  bus_txns_step rvc_sig_bus (scalar_drain_txns (hart_sbuf trapped)) after_fetch final ->
  hart_labeled_macro_step translate_addr_direct rvc_sig_cfg irqs mtime rvc_sig_bus h initial
    (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) va)
      ((fetch_txns ++ (walk ++ [txn])) ++ scalar_drain_txns (hart_sbuf trapped)))
    (set_sbuf trapped []) final /\
  bus_txns_step rvc_sig_bus (walk ++ [txn]) after_fetch after_fetch /\
  board_mmio_trace rvc_sig_board (walk ++ [txn]) =
    [(BusStore scalar_board_sig_version_write_pa_focused W8
        (mmio_store_word W8 value), BusFault)].
Proof.
  intros va source value txn buffered trapped Hwait Hnone Hempty Hfp Hdecode Hfetch
    Halign Htranslate Hpmp Hwalk Hsingle Hfetch_bus Hdrain.
  assert (Hrange : range_contains sail_sig_base sail_sig_size
      scalar_board_sig_version_write_pa_focused W8 = true) by reflexivity.
  assert (Hreject : scalar_sig_native_store_target
      scalar_board_sig_version_write_pa_focused W8 = ScalarSigRejected).
  { vm_compute. reflexivity. }
  pose proof (scalar_exact_board_translated_aligned_sig_store_device_fault_source
    va scalar_board_sig_version_write_pa_focused W8 source (hart_csr h)
    (hart_priv h) tlb_fetch tlb_data walk after_fetch
    Halign Hrange Htranslate Hwalk Hsingle Hreject) as Hsource.
  cbv zeta in Hsource.
  destruct Hsource as (Hderived_store & Hdata_bus & Hprojection).
  rewrite Hpmp in Hderived_store, Hdata_bus, Hprojection.
  assert (Hstore_eq : store_scalar_using translate_addr_direct rvc_sig_cfg
    (hart_csr h) (hart_priv h) [] tlb_fetch va W8
    (word_to_le_bytes W8 source) (walk ++ [txn])
    (StoreFault ExcStoreAccessFault va [] tlb_data)).
  { exact Hderived_store. }
  pose proof (scalar_source_fp_store_fault_from_served_data_at
    rvc_sig_cfg irqs mtime rvc_sig_bus h initial after_fetch after_fetch final
    Fp64 rs src (sext64 imm) (zext32 half) 2 tlb_fetch ic tlb_data [] fetch_txns
    (walk ++ [txn]) ExcStoreAccessFault va
    Hwait Hnone Hempty Hfp Hfetch Hstore_eq Hfetch_bus Hdata_bus Hdrain) as Hmacro.
  split; [exact Hmacro|]. split; [exact Hdata_bus|]. exact Hprojection.
Qed.

(** Admission for an observed compressed FSD at the SIG width-rejection slot.
    The fetch witness is the actual compressed fetch relation, so its source
    predicate supplies the `FetchOk 2` premise to the routed schedule below. *)
Definition scalar_rvc_fsd_sig_width_fault_observed_admission `{FloatOps}
    (board : VirtBoardConfig) step_no h s s_irq sampled mem fetched half rs src (imm : bv 12)
    compressed fetch_txns tlb_fetch ic t_fetch observed executed t_active
    reported body mem_after t_update t_irq t_write waiting final final_mem trace
    (initial_sys after_fetch_sys source_final : SysState) (irqs : IrqLines)
    (mtime : word64) walk tlb_data : Prop :=
  decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
  sail_misa_c_enabled fetched /\
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed half) fetched compressed fetched tr) /\
  Sail.execute compressed = ST.returnM (ST.ExecuteAs
    (scalar_sail_fp_store Fp64 imm rs src)) /\
  scalar_exact_board_fetch_match h (sample_retirement_state s_irq)
    (sys_rom initial_sys) (sys_ram initial_sys) fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb_fetch ic)
    (ST.F_RVC half) tlb_fetch fetched t_fetch /\
  sail_run (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
    (Sail.run_hart_active step_no) (sampled, mem) executed (observed, mem) t_active /\
  sail_run (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
    (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
    (put_sail_nextpc fetched (@add_vec_int 64%Z (sail_pc fetched) 2), mem)
    (ST.Trap (ST.register_lookup sail_priv_reg body, reported, sail_pc body))
    (body, mem_after) t_write /\
  sail_run (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_irq /\
  sail_run (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
    (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) [] /\
  sail_run (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
    (Sail.update_mip tt) (s, mem) tt (s_irq, mem) t_update /\
  scalar_source_single_hart after_fetch_sys /\
  fp_enabled (hart_csr h) = true /\
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None /\
  is_aligned (bv_add (read_xreg h rs) (sext64 imm)) W8 = true /\
  translate_addr_direct (board_to_platform_cfg
    (sail_rva20s64_board_config 0x80000000) 0) (hart_csr h) tlb_fetch
    (hart_priv h) AccStore (bv_add (read_xreg h rs) (sext64 imm)) walk
    (TransOk scalar_board_sig_version_write_pa_focused tlb_data) /\
  pmp_check (csr_pmp (hart_csr h))
    (effective_priv (hart_csr h) (hart_priv h) AccStore)
    scalar_board_sig_version_write_pa_focused W8 AccStore = true /\
  bus_txns_step (ram_bus_step (vb_ram_base (sail_rva20s64_board_config 0x80000000))
    (vb_ram_size (sail_rva20s64_board_config 0x80000000))) walk
    (sys_ram after_fetch_sys) (sys_ram after_fetch_sys) /\
  bus_txns_step (bus_route_step (sail_rva20s64_board_config 0x80000000) (MasterHart 0))
    fetch_txns initial_sys after_fetch_sys /\
  bus_txns_step (bus_route_step (sail_rva20s64_board_config 0x80000000) (MasterHart 0))
    (scalar_drain_txns (hart_sbuf (apply_trap
      (set_sbuf (set_icache (set_tlb h tlb_data) ic) []) false
      (exception_code ExcStoreAccessFault) (bv_add (read_xreg h rs) (sext64 imm)))))
    after_fetch_sys source_final /\
  sail_run (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
    (Sail.fetch tt) (sampled, mem) (ST.F_RVC half) (fetched, mem) t_fetch /\
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") /\
  sail_misa_c_enabled fetched /\
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed half) fetched compressed fetched tr) /\
  Sail.execute compressed = ST.returnM (ST.ExecuteAs
    (scalar_sail_fp_store Fp64 imm rs src)) /\
  R_hart h s /\ hart_wait h = false /\
  hart_sbuf h = [] /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt /\
  sampled = sample_retirement_state s_irq /\
  sail_macro_step (sail_scalar_physical_effects
    (sail_rva20s64_board_config 0x80000000)) step_no false (fun _ => true)
    s mem waiting final final_mem trace.

(** Combine the exact compressed observer and the routed source SIG schedule.
    The caller's matcher admission retains the actual fetch witness and both
    execution runs, so the result describes the same FSD in both semantics. *)
Theorem scalar_rvc_fsd_sig_width_fault_observed_matcher `{FloatOps}
    (board : VirtBoardConfig) step_no h s s_irq sampled mem fetched half rs src (imm : bv 12)
    compressed fetch_txns tlb_fetch ic t_fetch observed executed t_active
    reported body mem_after t_update t_irq t_write waiting final final_mem trace
    (initial_sys after_fetch_sys source_final : SysState) irqs mtime walk tlb_data :
  scalar_rvc_fsd_sig_width_fault_observed_admission board step_no h s s_irq
    sampled mem fetched half rs src imm compressed fetch_txns tlb_fetch ic t_fetch
    observed executed t_active reported body mem_after t_update t_irq t_write waiting final
    final_mem trace initial_sys after_fetch_sys source_final irqs mtime walk tlb_data ->
  sail_macro_observes_hart_outcome
      (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
      step_no false s mem waiting trace (sail_exception_outcome reported) /\
  exists routed,
    hart_labeled_macro_step translate_addr_direct
      rvc_sig_cfg irqs mtime rvc_sig_bus
      h initial_sys routed
        (set_sbuf (apply_trap
          (set_sbuf (set_icache (set_tlb h tlb_data) ic) []) false
          (exception_code ExcStoreAccessFault) (bv_add (read_xreg h rs) (sext64 imm))) [])
        source_final /\
  board_mmio_trace rvc_sig_board
      (walk ++ [(BusStore scalar_board_sig_version_write_pa_focused W8
        (le_bytes_to_word64 (word_to_le_bytes W8 (read_freg h src))), BusFault)]) =
      [(BusStore scalar_board_sig_version_write_pa_focused W8
        (mmio_store_word W8 (le_bytes_to_word64
          (word_to_le_bytes W8 (read_freg h src)))), BusFault)].
Proof.
  intros Hadmit.
  unfold scalar_rvc_fsd_sig_width_fault_observed_admission in Hadmit.
  destruct Hadmit as (Hdecoded & Hc & Hdecode & Hlower & Hmatched & Hactive
    & Hwrite & Hirq & Hreenter & Hupdate & Hsingle & Hfp & Hnone & Halign
    & Htranslate & Hpmp & Hwalk & Hfetch_bus & Hdrain & Hfetch & Help & Hc' & Hdecode' & Hlower'
    & Hrel & Hwait & Hempty & Hirq_active & Hsampled & Hrun).
  destruct Hmatched as (Hsource_fetch & _).
  assert (Hfetch_store : fetch_instr_using translate_addr_direct
      (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0) h fetch_txns
      (FetchOk 2 (zext32 half) (Some (I_FStore Fp64 rs src (sext64 imm))) tlb_fetch ic)).
  { rewrite Hdecoded in Hsource_fetch. exact Hsource_fetch. }
  pose proof (scalar_rvc_fsd_store_width_fault_macro_observed
    (sail_rva20s64_board_config 0x80000000) step_no h s s_irq sampled mem fetched half
    rs src imm compressed t_update t_irq t_fetch observed executed t_active reported body
    mem_after t_write waiting final final_mem trace
    Hdecoded Hc Hdecode Hlower Hupdate Hirq Hreenter Hfetch Help Hactive Hwrite
    Hrel Hwait Hirq_active Hsampled Hrun) as Hobserved.
  (* The routed source schedule below supplies the transaction-level side. *)
  destruct (scalar_source_rvc_fsd_sig_width_fault_schedule
    h initial_sys after_fetch_sys source_final irqs mtime rs src imm half fetch_txns walk
    tlb_fetch tlb_data ic Hwait Hnone Hempty Hfp Hdecoded Hfetch_store Halign Htranslate
    Hpmp Hwalk Hsingle Hfetch_bus Hdrain) as (Hsource & Hroute & Hprojection).
  split; [exact Hobserved|]. exists (mkHartMacroObservation
    (HTrap false (exception_code ExcStoreAccessFault)
      (bv_add (read_xreg h rs) (sext64 imm)))
    ((fetch_txns ++ (walk ++ [(BusStore scalar_board_sig_version_write_pa_focused W8
      (le_bytes_to_word64 (word_to_le_bytes W8 (read_freg h src))), BusFault)])) ++
      scalar_drain_txns (hart_sbuf (apply_trap
        (set_sbuf (set_icache (set_tlb h tlb_data) ic) []) false
        (exception_code ExcStoreAccessFault) (bv_add (read_xreg h rs) (sext64 imm)))))).
  split; [exact Hsource|]. exact Hprojection.
Qed.

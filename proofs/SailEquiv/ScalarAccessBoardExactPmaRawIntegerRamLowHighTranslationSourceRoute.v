(** * Pair a raw integer split-store virtual fault with its source STORE fault macro *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  ScalarAccessBoardExactPmaRawIntegerRamLowHighTranslationExecuteAdapter
  ScalarAccessSourceStoreTrapLength ScalarAccessSourceBoardMacro SailScalarPhysicalBus
  ClockBridge ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessOrdinaryTrapHandler ScalarAccessPaging PmpEquiv ScalarAccessSourceRamTrace
  StoreBuffer HartStateEquiv ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ICacheBoundary PCBridge ScalarAccessExecuteStore SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import RamChunks.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Open Scope Z_scope.

(** The adapter's generated virtual write fault and the ordinary source STORE
    fault share the same exact split transaction trace. The explicit routed
    bus premise lets callers discharge this theorem using the board RAM route
    classifier while keeping the execute callback independent of routing. *)
Theorem scalar_exact_board_raw_integer_ram_low_high_translation_source_route
    h entry mid_tlb rom ram va pa_low w first (source : bv 64) exc
    (walk_low walk_high fetch_bus : list BusTxn) raw ic
    (bus : BusSlaveRel RamState) irqs mtime:
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let width := width_bytes_Z w in
  let va_high := @add_vec_int 64 va first in
  let low_bytes := firstn (Z.to_nat first) (word_to_le_bytes w source) in
  let mid_ram := mem_write_bytes ram pa_low low_bytes in
  let data_bus := List.app
    (List.app walk_low (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes))) walk_high in
  let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
  let rs1 := bv_extract 15 5 raw in
  let rs2 := bv_extract 20 5 raw in
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  source = read_xreg h rs2 ->
  va = bv_add (read_xreg h rs1) (sext64 imm) ->
  fetch_instr_using translate_addr_direct cfg h fetch_bus
    (FetchOk 4 raw (Some (I_Store w rs1 rs2 (sext64 imm))) (hart_tlb h) ic) ->
  bus_txns_step bus fetch_bus ram ram ->
  bus_txns_step bus data_bus ram mid_ram ->
  bus_txns_step bus (map drain_txn (hart_sbuf
    (apply_trap (set_sbuf (set_icache (set_tlb h mid_tlb) ic) [])
      false (exception_code exc) va_high))) mid_ram mid_ram ->
  R_hart h entry ->
  R_scalar_direct_translation_cache (hart_tlb h) entry ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  is_aligned va w = false ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccStore) = true ->
  translate_addr_direct cfg (hart_csr h) (hart_tlb h) (hart_priv h) AccStore va
    walk_low (TransOk pa_low mid_tlb) ->
  bus_txns_step (ram_bus_step
    (vb_ram_base (sail_rva20s64_board_config 0x80000000))
    (vb_ram_size (sail_rva20s64_board_config 0x80000000))) walk_low ram ram ->
  scalar_first_denied (scalar_physical_checks (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccStore) AccStore pa_low
    (Z.to_nat first) pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base (sail_rva20s64_board_config 0x80000000))
    (vb_ram_size (sail_rva20s64_board_config 0x80000000)) pa_low (Z.to_nat first) = true ->
  translate_addr_direct cfg (hart_csr h) mid_tlb (hart_priv h) AccStore
    (@add_vec_int 64 va first) walk_high (TransFault exc) ->
  bus_txns_step (ram_bus_step
    (vb_ram_base (sail_rva20s64_board_config 0x80000000))
    (vb_ram_size (sail_rva20s64_board_config 0x80000000))) walk_high mid_ram mid_ram ->
  (icache_byte_matches_ram ram ic -> icache_byte_matches_ram mid_ram ic) ->
  exists body exception data_txns trace,
    scalar_address_exception exc exception /\
    store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) []
      (hart_tlb h) va w (word_to_le_bytes w source) data_txns
      (StoreFault exc va_high [] mid_tlb) /\
    Forall scalar_ram_load_store_success data_txns /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width (scalar_store_payload w source)
        (ST.Store ST.Data)
        {| ST.AccessInfo_eff_privilege := pmp_sail_priv
            (effective_priv (hart_csr h) (hart_priv h) AccStore);
           ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
        false false false)
      (entry, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
        scalar_address_exception_context exception va_high, sail_pc body)))
      (body, mkSailPhysicalMemory rom mid_ram) trace /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false (exception_code exc) va_high)
        (List.app (List.app fetch_bus data_txns) (map drain_txn (hart_sbuf
          (apply_trap (set_sbuf (set_icache (set_tlb h mid_tlb) ic) [])
            false (exception_code exc) va_high)))))
      (set_sbuf (apply_trap (set_sbuf (set_icache (set_tlb h mid_tlb) ic) [])
        false (exception_code exc) va_high) []) mid_ram.
Proof.
  intros board cfg handle mem width va_high low_bytes mid_ram data_bus imm rs1 rs2
    Hempty Hwait Hnone Hsource Hva Hfetch Hfetch_bus Hdata_bus Hdrain
    Hentry Hcache Hpaging Hsatp Hlegal Hcontrols Halign Hfirst Hsplit Hactive
    Hlow Hwalk_low Hallow Hrange Hhigh Hwalk_high Hpreserve.
  destruct (scalar_exact_board_raw_integer_ram_low_high_translation_fault_from_walks
    h mid_tlb entry rom ram va pa_low w first source exc walk_low walk_high
    Hentry Hcache Hpaging Hsatp Hlegal Hcontrols Halign Hfirst Hsplit Hactive
    Hlow Hwalk_low Hallow Hrange Hhigh Hwalk_high)
    as (body & exception & trace & Hrelated & Hbody_cache & Hframe & Hkind
      & Hstore & Hdrain_low & Hgenerated_bus & Hsafe & Hwrite).
  exists body, exception, data_bus, trace.
  assert (Hstore_source : store_scalar_using translate_addr_direct cfg
    (hart_csr h) (hart_priv h) (hart_sbuf h) (hart_tlb h)
    (bv_add (read_xreg h rs1) (sext64 imm)) w
    (word_to_le_bytes w (read_xreg h rs2)) data_bus
    (StoreFault exc va_high [] mid_tlb)).
  { rewrite <- Hsource, <- Hva. rewrite <- Hempty in Hstore at 1. exact Hstore. }
  assert (Hsource_bus : bus_txns_step bus (List.app fetch_bus data_bus) ram mid_ram).
  { eapply bus_txns_step_append; [exact Hfetch_bus|exact Hdata_bus]. }
  pose proof (scalar_source_store_fault_macro_at_length cfg translate_addr_direct irqs mtime h
    ram mid_ram mid_ram bus w imm rs1 rs2 4 raw (hart_tlb h) ic mid_tlb
    fetch_bus data_bus exc va_high [] Hempty Hwait Hnone Hfetch Hstore_source Hsource_bus Hdrain)
    as Hsource_macro.
  split; [exact Hkind|].
  split; [exact Hstore|].
  split; [exact Hsafe|].
  split; [exact Hwrite|exact Hsource_macro].
Qed.

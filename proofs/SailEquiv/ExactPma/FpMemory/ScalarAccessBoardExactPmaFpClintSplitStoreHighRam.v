(** * Reflect the RAM high fragment after an accepted CLINT low fragment *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessBoardCachePostlude HartStateEquiv FenceEquiv PmpEquiv ScalarAccessDirectTranslationCache ScalarPagingProfilePreservation SatpModePreservation ScalarAccessBoardControls ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslationReflect Sv39EquivPmpScan ScalarAccessBoardExactPmaStoreFragmentWriteReflect Sv39EquivWalkRun.

Import ListNotations.
Open Scope Z_scope.

(** The low fragment may have updated CLINT in the machine system, but it does
    not change RAM.  This helper reflects the second fragment from that state;
    its hart relation is explicitly based on the CLINT-updated register state. *)
Theorem scalar_exact_board_fp_clint_split_store_high_ram_reflects
    h low_regs (high_regs : ST.regstate) rom ram va_high pa_high ai
    (data : mword 32) pbmt translated translate_trace reported final trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let bus := ram_bus_step base size in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory rom ram in
  let bytes := bv_to_little_endian 4 8 (bv_unsigned data) in
  let buffer := sbuf_enqueue_bytes_aux pa_high bytes in
  let final_ram := mem_write_bytes ram pa_high bytes in
  R_hart h low_regs ->
  R_scalar_direct_translation_cache (hart_tlb h) low_regs ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 low_regs ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  (forall walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va_high walk
      (TransOk pa_high tlb') ->
    bus_txns_step bus walk ram ram ->
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high 4 pma_ram_attrs) = None /\
    sail_physical_byte_range base size pa_high 4 = true) ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va_high) (ST.Store ST.Data)
      (ST.AccessInfo_eff_privilege ai))
    (low_regs, mem) (Values.Ok (ST.Physaddr pa_high, pbmt, tt)) translated translate_trace ->
  sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va_high) 4 data
      (ST.Store ST.Data) ai false false false)
    (low_regs, mem) (Values.Ok reported) final trace ->
  exists high_regs tlb' walk writes_trace,
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va_high walk
      (TransOk pa_high tlb') /\
    Sv39EquivWalkRun.ptw_read_txns base size translate_trace = walk /\
    bus_txns_step bus walk ram ram /\
    scalar_write_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
      [(va_high, 4%nat)] bytes walk (StoreOk buffer tlb') /\
    bus_txns_step bus (scalar_drain_txns buffer) ram final_ram /\
    bus_txns_step bus (walk ++ scalar_drain_txns buffer) ram final_ram /\
    pbmt = ST.PBMT_PMA /\
    translated = (high_regs, mem) /\
    reported = true /\
    final = (high_regs, mkSailPhysicalMemory rom final_ram) /\
    trace = translate_trace ++ writes_trace /\
    R_hart (set_tlb h tlb') high_regs /\
    R_scalar_direct_translation_cache tlb' high_regs /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r high_regs = ST.register_lookup r low_regs).
Proof.
  intros board cfg handle base size bus cs priv eff mem bytes buffer final_ram
    Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo Hroute Htranslate Hwrite.
  eapply (scalar_exact_board_store_fragment_write_reflects
    0x80000000 h low_regs rom ram va_high pa_high 4 ai data pbmt translated
    translate_trace reported final trace); try assumption; lia.
Qed.

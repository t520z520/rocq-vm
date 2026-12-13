(** * A matched split-load data phase ending with a PMP fault *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessFaultAddress RamChunks ScalarAccessBoardExactPmaTranslatedMemoryReadRange SailBridge SailPhysicalBus SailScalarPhysicalBus ScalarAccessSourceBoardMacro
  Sv39EquivPmpScan ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmpFaultFromWalk.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_memory_low_high_pmp_fault_body_width
    from_rom high_rom h sys va pa_low pa_high fault w len second walk_low walk_high tlb_mid tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let high_va := fst second in
  let fault_va := scalar_fault_address high_va pa_high fault in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_exact_board_memory_read_range from_rom cs eff pa_low len ->
  scalar_source_single_hart sys ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad high_va walk_high (TransOk pa_high tlb') ->
  scalar_exact_board_memory_range_pmp_denied high_rom cs eff pa_high (snd second) fault ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  bus_txns_step bus walk_low sys sys ->
  bus_txns_step bus walk_high sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_load_access_fault_body sys h va fault_va w tlb'
    (fun data devices => exists reads_low reads_high prefix_len,
      data = (walk_low ++ reads_low) ++ (walk_high ++ reads_high) /\
      devices = [] /\
      flat_map data_read_bytes reads_high = addressed_bytes pa_high
        (mem_read_bytes (scalar_exact_board_read_image high_rom sys) pa_high prefix_len) /\
      (prefix_len <= snd second)%nat).
Proof.
  intros cs priv tlb eff ram high_va fault_va
    Hmis Hactive Hplan Hsrc_low Hallow_low Hsingle Hsrc_high Hdeny
    Hram_low Hram_high Hroute_low Hroute_high Hpaging Hsatp Hlegal.
  intros body Hhart Hcache Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  destruct (scalar_exact_board_translated_memory_low_high_pmp_fault_from_walks
    from_rom high_rom h sys body va pa_low pa_high fault w len second walk_low walk_high tlb_mid tlb'
    Hmis Hactive Hplan Hsrc_low Hallow_low Hsingle Hsrc_high Hdeny
    Hram_low Hram_high Hroute_low Hroute_high Hhart Hcache Hpaging Hsatp
    Hregions Hhtif (fun _ => Huser) Hsse Hpbmt Hlegal) as
    (mid & high & tlo & thi & tread & reads_low & reads_high & prefix_len &
      _ & _ & _ & _ & Hread & Hload & Hbus & Hprojection & Hbytes & Hprefix & Hrelated & Hcache' & Hframe).
  exists high, ((walk_low ++ reads_low) ++ (walk_high ++ reads_high)), [], tread.
  split; [exists reads_low, reads_high, prefix_len; exact (conj eq_refl (conj eq_refl (conj Hbytes Hprefix)))|].
  exact (conj Hread (conj Hload (conj Hbus (conj Hprojection
    (conj Hrelated (conj Hcache' Hframe)))))).
Qed.

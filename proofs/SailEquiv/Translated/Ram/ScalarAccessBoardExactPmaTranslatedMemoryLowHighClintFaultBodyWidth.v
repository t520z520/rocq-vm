(** * A matched doubleword data phase ending with a faulting CLINT range *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslatedMemoryReadRange ScalarAccessBoardExactPmaAddresses ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder SailBridge SailPhysicalBus SailScalarPhysicalBus ScalarAccessSourceBoardMacro
  Sv39EquivPmpScan ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighClintFaultFromWalk.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_memory_low_high_clint_fault_width_body
    from_rom h sys va w pa_low pa_high len second walk_low walk_high tlb_mid tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let fault_va := fst second in
  let chunk := scalar_uniform_width pa_high (snd second) in
  let allowed := negb (scalar_aligned_odd_range pa_high (snd second)) &&
    pmp_check (csr_pmp cs) eff pa_high chunk AccLoad in
  let suffix := if allowed then [scalar_clint_window_load_fault_txn pa_high chunk] else [] in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_exact_board_memory_read_range from_rom cs eff pa_low len ->
  scalar_source_single_hart sys ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad fault_va walk_high (TransOk pa_high tlb') ->
  scalar_clint_window pa_high (Z.of_nat (snd second)) ->
  (allowed = true -> scalar_clint_native_register_rejected pa_high chunk) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  bus_txns_step bus walk_low sys sys ->
  bus_txns_step bus walk_high sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_load_access_fault_body sys h va fault_va w tlb'
    (fun data devices => exists reads_low,
      data = (walk_low ++ reads_low) ++ (walk_high ++ suffix) /\
      devices = suffix).
Proof.
  intros cs priv tlb eff ram fault_va chunk allowed suffix
    Hmis Hactive Hplan Hsrc_low Hallow_low Hsingle Hsrc_high Hwindow Hreject
    Hram_low Hram_high Hroute_low Hroute_high Hpaging Hsatp Hlegal.
  intros body Hhart Hcache Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  destruct (scalar_exact_board_translated_memory_low_high_clint_fault_from_walks
    from_rom h sys body va pa_low pa_high w len second walk_low walk_high tlb_mid tlb'
    Hmis Hactive Hplan Hsrc_low Hallow_low Hsingle Hsrc_high Hwindow Hreject
    Hram_low Hram_high Hroute_low Hroute_high Hhart Hhartid Hcache Hpaging Hsatp
    Hregions Hhtif (fun _ => Huser) Hsse Hpbmt Hlegal) as
    (mid & high & tlo & thi & tread & reads_low &
      _ & _ & _ & _ & Hread & Hload & Hbus & Hprojection & Hrelated & Hcache' & Hframe).
  exists high, ((walk_low ++ reads_low) ++ (walk_high ++ suffix)), suffix, tread.
  split; [exists reads_low; split; reflexivity|].
  exact (conj Hread (conj Hload (conj Hbus (conj Hprojection
    (conj Hrelated (conj Hcache' Hframe)))))).
Qed.

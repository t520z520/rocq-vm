(** * First-fragment translated load faults at an architectural access width *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessFaultAddress
  SailScalarPhysicalBus ScalarAccessSourceBoardMacro Sv39EquivPmpScan
  ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmpFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedFirstRangeLoadProtectionFaultBodyWidth
  ScalarAccessBoardExactPmaTranslatedFirstClintRangeLoadFaultBody
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaTranslatedFirstW8LoadFaultBody.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

(** The three-way first-fragment dispatcher for an arbitrary architectural width. *)
Theorem scalar_exact_board_translated_first_load_fault_body_width
    sys h va w len second pa walk tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') ->
  scalar_exact_board_first_w8_load_access_failure cs eff pa len ->
  scalar_source_single_hart sys ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  bus_txns_step bus walk sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists fault_va matches,
    scalar_exact_board_translated_load_access_fault_body sys h va fault_va w tlb' matches.
Proof.
  intros cs priv eff ram Hmis Hactive Hplan Hwalk Hfailure Hsingle
    Hram Hroute Hpaging Hsatp Hlegal.
  destruct Hfailure as [Hpma | [[from_rom [fault Hdenied]] | [Hwindow Hreject]]].
  - exists va. eexists.
    eapply scalar_exact_board_translated_first_range_load_protection_fault_width_body;
      try eassumption.
    left. split; [exact Hpma | reflexivity].
  - exists (scalar_fault_address va pa fault). eexists.
    eapply scalar_exact_board_translated_first_range_load_protection_fault_width_body;
      try eassumption.
    right. exists from_rom, fault. split; [exact Hdenied | reflexivity].
  - exists va. eexists.
    eapply scalar_exact_board_translated_first_clint_range_load_fault_body; eassumption.
Qed.

(** * Access faults on the first fragment of a translated W8 load *)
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
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Definition scalar_exact_board_first_w8_load_access_failure cs eff pa len : Prop :=
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None \/
  (exists from_rom fault,
    scalar_exact_board_memory_range_pmp_denied from_rom cs eff pa len fault) \/
  (scalar_clint_window pa (Z.of_nat len) /\
   (negb (scalar_aligned_odd_range pa len) &&
    pmp_check (csr_pmp cs) eff pa (scalar_uniform_width pa len) AccLoad = true ->
    scalar_clint_native_register_rejected pa (scalar_uniform_width pa len))).

Theorem scalar_exact_board_translated_first_w8_load_fault_body
    sys h va len second pa walk tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, len); second] ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') ->
  scalar_exact_board_first_w8_load_access_failure cs eff pa len ->
  scalar_source_single_hart sys ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists fault_va matches,
    scalar_exact_board_translated_load_access_fault_body sys h va fault_va W8 tlb' matches.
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


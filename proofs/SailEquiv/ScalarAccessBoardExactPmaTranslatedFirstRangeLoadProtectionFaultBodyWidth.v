(** * A matched scalar load stopped by a first translated range protection fault *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessFaultAddress
  SailBridge SailPhysicalBus SailScalarPhysicalBus ScalarAccessSourceBoardMacro
  Sv39EquivPmpScan ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmpFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedMemoryFirstRangePmaFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedMemoryFirstRangePmpFaultFromWalk.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_first_range_load_protection_fault_width_body
    h sys va pa target w len second walk tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  ((pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None /\ target = va) \/
   exists from_rom fault,
     scalar_exact_board_memory_range_pmp_denied from_rom cs eff pa len fault /\
     target = scalar_fault_address va pa fault) ->
  scalar_source_single_hart sys ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  bus_txns_step bus walk sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_load_access_fault_body sys h va target w tlb'
    (fun data devices => exists reads, data = walk ++ reads /\ devices = []).
Proof.
  intros cs priv tlb eff ram Hmis Hactive Hplan Hsource Hfailure Hsingle
    Hram Hroute Hpaging Hsatp Hlegal.
  intros body Hhart Hcache Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  destruct Hfailure as [[Hdeny Heq] | [from_rom [fault [Hdeny Heq]]]]; subst target.
  - destruct (scalar_exact_board_translated_memory_first_range_pma_fault_from_walk
      h sys body va pa w len second walk tlb' Hmis Hactive Hplan Hsource
      Hdeny Hram Hroute Hhart Hcache Hpaging Hsatp Hregions Hhtif
      (fun _ => Huser) Hsse Hpbmt Hlegal) as
      (translated & ttrans & tread & _ & _ & Hread & Hload & Hbus & Hprojection &
        Hrelated & Hcache' & Hframe).
    exists translated, walk, [], tread.
    split; [exists []; split; [symmetry; apply app_nil_r|reflexivity]|].
    exact (conj Hread (conj Hload (conj Hbus (conj Hprojection
      (conj Hrelated (conj Hcache' Hframe)))))).
  - destruct (scalar_exact_board_translated_memory_first_range_pmp_fault_from_walk
      from_rom h sys body va pa fault w len second walk tlb' Hmis Hactive Hplan Hsource
      Hdeny Hsingle Hram Hroute Hhart Hcache Hpaging Hsatp Hregions Hhtif
      (fun _ => Huser) Hsse Hpbmt Hlegal) as
      (translated & ttrans & tread & reads & prefix_len & _ & _ & Hread & Hload &
        Hbus & Hprojection & Hbytes & Hprefix & Hrelated & Hcache' & Hframe).
    exists translated, (walk ++ reads), [], tread.
    split; [exists reads; split; reflexivity|].
    exact (conj Hread (conj Hload (conj Hbus (conj Hprojection
      (conj Hrelated (conj Hcache' Hframe)))))).
Qed.

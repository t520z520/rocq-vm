(** * A first translated CLINT range faults before the second walk *)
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
  ScalarAccessBoardExactPmaTranslatedFirstClintRangeFaultFromWalk
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaClintNarrowWindowSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_first_clint_range_load_fault_body
    h sys va pa w len second walk tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let chunk := scalar_uniform_width pa len in
  let allowed := negb (scalar_aligned_odd_range pa len) && pmp_check (csr_pmp cs) eff pa chunk AccLoad in
  let reads := if allowed then [scalar_clint_window_load_fault_txn pa chunk] else [] in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  scalar_clint_window pa (Z.of_nat len) ->
  (allowed = true -> scalar_clint_native_register_rejected pa chunk) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  bus_txns_step bus walk sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_load_access_fault_body sys h va va w tlb'
    (fun data devices => data = walk ++ reads /\ devices = reads).
Proof.
  intros cs priv tlb eff ram chunk allowed reads Hmis Hactive Hplan Hsource Hwindow Hreject
    Hram Hroute Hpaging Hsatp Hlegal.
  intros body Hhart Hcache Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  destruct (scalar_exact_board_translated_first_clint_range_fault_from_walk
      h sys body va pa w len second walk tlb' Hmis Hactive Hplan Hsource
      Hwindow Hreject Hhartid Hram Hroute Hhart Hcache Hpaging Hsatp Hregions Hhtif
      (fun _ => Huser) Hsse Hpbmt Hlegal) as
      (translated & ttrans & tread & _ & _ & Hread & Hload & Hbus & Hprojection &
        Hrelated & Hcache' & Hframe).
  exists translated, (walk ++ reads), reads, tread.
  split; [split; reflexivity|].
  exact (conj Hread (conj Hload (conj Hbus (conj Hprojection
    (conj Hrelated (conj Hcache' Hframe)))))).
Qed.

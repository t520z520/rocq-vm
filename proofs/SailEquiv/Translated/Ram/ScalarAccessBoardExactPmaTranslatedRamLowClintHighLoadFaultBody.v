(** * A matched data phase with an accepted RAM read and a high CLINT fault *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus ScalarAccessSourceBoardMacro
  Sv39EquivPmpScan ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaTranslatedW8LoadAccessFaultBody
  ScalarAccessBoardExactPmaTranslatedRamLowClintHighLoadFaultFromWalk.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_ram_low_clint_high_load_fault_body
    h sys va pa_low pa_high second walk_low walk_high tlb_mid tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let fault_va := fst second in
  let allowed_high := pmp_check (csr_pmp cs) eff pa_high W4 AccLoad in
  let suffix := if allowed_high then [scalar_clint_window_load_fault_txn pa_high W4] else [] in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_low 4 pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low 4 = true ->
  scalar_source_single_hart sys ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad fault_va walk_high (TransOk pa_high tlb') ->
  scalar_clint_window pa_high 4 ->
  (allowed_high = true -> scalar_clint_native_register_rejected pa_high W4) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  bus_txns_step bus walk_high sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_w8_load_access_fault_body sys h va fault_va tlb'
    (fun data devices => exists reads_low,
      data = (walk_low ++ reads_low) ++ (walk_high ++ suffix) /\ devices = suffix).
Proof.
  intros cs priv tlb eff ram fault_va allowed_high suffix
    Hmis Hactive Hplan Hsrc_low Hallow_low Hrange_low Hsingle Hsrc_high Hwindow_high Hreject
    Hram_low Hram_high Hroute_high Hpaging Hsatp Hlegal.
  intros body Hhart Hcache Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  destruct (scalar_exact_board_translated_ram_low_clint_high_load_fault_from_walks
    h sys body va pa_low pa_high second walk_low walk_high tlb_mid tlb'
    Hmis Hactive Hplan Hsrc_low Hallow_low Hrange_low Hsingle Hsrc_high Hwindow_high Hreject
    Hram_low Hram_high Hroute_high Hhart Hcache Hpaging Hsatp Hhartid Hclint Hregions Hhtif
    (fun _ => Huser) Hsse Hpbmt Hlegal) as (mid & high & tlo & thi & tread & reads_low &
    _ & _ & _ & _ & Hread & Hload & Hbus & Hprojection & Hrelated & Hcache' & Hframe).
  exists high, ((walk_low ++ reads_low) ++ (walk_high ++ suffix)), suffix, tread.
  exact (conj (ex_intro _ reads_low (conj eq_refl eq_refl)) (conj Hread (conj Hload
    (conj Hbus (conj Hprojection (conj Hrelated (conj Hcache' Hframe))))))).
Qed.

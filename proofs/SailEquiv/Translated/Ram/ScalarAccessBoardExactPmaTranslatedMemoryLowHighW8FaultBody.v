(** * Access faults after a successful low RAM or ROM load fragment *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailPhysicalBus SailScalarPhysicalBus ScalarAccessSourceBoardMacro
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmpFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmaFaultBodyWidth
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmpFaultBodyWidth
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighClintFaultBodyWidth
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighSigFaultBodyWidth
  ScalarAccessBoardExactPmaTranslatedMmioProjection.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_high_w8_load_access_failure cs eff pa len : Prop :=
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None \/
  (exists from_rom denied, scalar_exact_board_memory_range_pmp_denied from_rom cs eff pa len denied) \/
  (scalar_clint_window pa (Z.of_nat len) /\
    (negb (scalar_aligned_odd_range pa len) &&
      pmp_check (csr_pmp cs) eff pa (scalar_uniform_width pa len) AccLoad = true ->
      scalar_clint_native_register_rejected pa (scalar_uniform_width pa len))) \/
  (pa = scalar_sig_version_load_pa /\
    (len = 4%nat -> pmp_check (csr_pmp cs) eff pa W4 AccLoad = false)).

Theorem scalar_exact_board_translated_memory_low_high_w8_fault_body
    from_rom h sys va len second pa_low pa_high walk_low walk_high tlb_mid tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, len); second] ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_exact_board_memory_read_range from_rom cs eff pa_low len ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad (fst second) walk_high (TransOk pa_high tlb') ->
  scalar_exact_board_high_w8_load_access_failure cs eff pa_high (snd second) ->
  scalar_source_single_hart sys ->
  bus_txns_step ram_bus walk_low ram ram ->
  bus_txns_step ram_bus walk_high ram ram ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists fault_va result,
    scalar_exact_board_translated_load_access_fault_body sys h va fault_va W8 tlb' result.
Proof.
  intros cs priv eff ram Hactive Hplan Hlow Hrange Hhigh Hfault Hsingle Hram_low Hram_high
    Hpaging Hsatp Hlegal.
  pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
    Hsingle Hlow Hram_low) as Hroute_low.
  pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
    Hsingle Hhigh Hram_high) as Hroute_high.
  assert (Hmis : is_aligned va W8 = false).
  { destruct (is_aligned va W8) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned _ W8 true Halign) in Hplan. discriminate. }
  destruct Hfault as [Hpma | [(high_rom & denied & Hpmp) | [(Hwindow & Hreject) | (Hpa & Hsig)]]].
  - do 2 eexists.
    exact (scalar_exact_board_translated_memory_low_high_pma_fault_body_width
      from_rom h sys va pa_low pa_high W8 len second walk_low walk_high tlb_mid tlb'
      Hmis Hactive Hplan Hlow Hrange Hsingle Hhigh Hpma Hram_low Hram_high
      Hroute_low Hroute_high Hpaging Hsatp Hlegal).
  - do 2 eexists.
    exact (scalar_exact_board_translated_memory_low_high_pmp_fault_body_width
      from_rom high_rom h sys va pa_low pa_high denied W8 len second walk_low walk_high tlb_mid tlb'
      Hmis Hactive Hplan Hlow Hrange Hsingle Hhigh Hpmp Hram_low Hram_high
      Hroute_low Hroute_high Hpaging Hsatp Hlegal).
  - do 2 eexists.
    exact (scalar_exact_board_translated_memory_low_high_clint_fault_width_body
      from_rom h sys va W8 pa_low pa_high len second walk_low walk_high tlb_mid tlb'
      Hmis Hactive Hplan Hlow Hrange Hsingle Hhigh Hwindow Hreject Hram_low Hram_high
      Hroute_low Hroute_high Hpaging Hsatp Hlegal).
  - subst pa_high. do 2 eexists.
    exact (scalar_exact_board_translated_memory_low_high_sig_fault_width_body
      from_rom h sys va W8 pa_low len second walk_low walk_high tlb_mid tlb'
      Hmis Hactive Hplan Hlow Hrange Hsingle Hhigh Hsig Hram_low Hram_high
      Hroute_low Hroute_high Hpaging Hsatp Hlegal).
Qed.

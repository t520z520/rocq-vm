(** * A matched data phase after a CLINT read and a high protection fault *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  Sv39EquivPmpScan ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaTranslatedW8LoadAccessFaultBody
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighPmpFaultFromWalk
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighPmaFaultFromWalk.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Definition scalar_exact_board_translated_high_load_any_protection_denied cs priv pa : Prop :=
  pma_check_range cfg pa 4 AccLoad false false = None \/
  pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa W4 AccLoad = false.

Theorem scalar_exact_board_clint_translated_first_load_high_any_protection_fault_body
    h sys va pa_low pa_high second walk_low walk_high tlb_mid tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let fault_va := fst second in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad fault_va walk_high (TransOk pa_high tlb') ->
  scalar_exact_board_translated_high_load_any_protection_denied cs priv pa_high ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  bus_txns_step bus walk_low sys sys ->
  bus_txns_step bus walk_high sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_w8_load_access_fault_body sys h va fault_va tlb'
    (fun data devices => exists v,
      data = walk_low ++ (BusLoad pa_low W4 RData, BusOk v) :: walk_high /\
      devices = [(BusLoad pa_low W4 RData, BusOk v)]).
Proof.
  intros cs priv tlb eff ram fault_va Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low Haccept
    Hallow_low Hsrc_high Hdeny Hram_low Hram_high Hroute_low Hroute_high Hpaging Hsatp Hlegal.
  intros body Hhart Hcache Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  destruct Hdeny as [Hpma | Hpmp].
  2: destruct (pma_check_range cfg pa_high 4 AccLoad false false) as [attrs |] eqn:Hpma.
  3: clear Hpmp.
  all: first
    [ pose proof (scalar_exact_board_clint_translated_first_load_high_pma_fault_from_walks
        h sys body va pa_low pa_high second walk_low walk_high tlb_mid tlb'
        Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low Haccept Hallow_low
        Hsrc_high Hpma Hram_low Hram_high Hroute_low Hroute_high
        Hhart Hcache Hpaging Hsatp Hhartid Hclint Hregions Hhtif (fun _ => Huser) Hsse Hpbmt Hlegal) as Hrun
    | pose proof (scalar_exact_board_clint_translated_first_load_high_pmp_fault_from_walks
        h sys body va pa_low pa_high second walk_low walk_high tlb_mid tlb' attrs
        Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low Haccept Hallow_low
        Hsrc_high Hpma Hpmp Hram_low Hram_high Hroute_low Hroute_high
        Hhart Hcache Hpaging Hsatp Hhartid Hclint Hregions Hhtif (fun _ => Huser) Hsse Hpbmt Hlegal) as Hrun ].
  all: destruct Hrun as (mid & high & tlo & thi & tread & v & _ & _ & _ & _ &
    Hread & Hload & Hbus & Hprojection & Hrelated & Hcache' & Hframe).
  all: exists high, (walk_low ++ (BusLoad pa_low W4 RData, BusOk v) :: walk_high),
    [(BusLoad pa_low W4 RData, BusOk v)], tread.
  all: exact (conj (ex_intro _ v (conj eq_refl eq_refl)) (conj Hread (conj Hload
    (conj Hbus (conj Hprojection (conj Hrelated (conj Hcache' Hframe))))))).
Qed.

(** * Classify a CLINT low word followed by a high access fault *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus BoardMmioTrace
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighAnyProtectionFaultBody
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighFaultFromWalk
  ScalarAccessBoardExactPmaClintTranslatedWordLoadFaultSource
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessSourceBoardMacro
  ScalarAccessSourceRamTrace
  ScalarAccessSourceSuccessfulBusResponses
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaTranslatedW8LoadAccessFaultBody.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Definition scalar_exact_board_clint_high_load_fault_route cs priv pa : Prop :=
  scalar_exact_board_translated_high_load_any_protection_denied cs priv pa \/
  (scalar_clint_window pa 4 /\
   pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa W4 AccLoad = true /\
   scalar_clint_native_register_rejected pa W4).

Definition scalar_exact_board_clint_high_load_fault_match
    (walk_low : list BusTxn) (pa_low : paddr) (walk_high : list BusTxn)
    (pa_high : paddr) (cs : CsrState) (priv : PrivilegeMode) :
    list BusTxn -> list BusTxn -> Prop :=
  fun data devices => exists v suffix,
    data = walk_low ++ (BusLoad pa_low W4 RData, BusOk v) :: walk_high ++ suffix /\
    devices = [(BusLoad pa_low W4 RData, BusOk v)] ++ suffix /\
    (suffix = [] \/ suffix = [scalar_clint_window_load_fault_txn pa_high W4]).

Theorem scalar_exact_board_clint_translated_first_load_high_access_fault_route_body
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
  scalar_exact_board_clint_high_load_fault_route cs priv pa_high ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  bus_txns_step bus walk_low sys sys ->
  bus_txns_step bus walk_high sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_load_access_fault_body sys h va fault_va W8 tlb'
    (scalar_exact_board_clint_high_load_fault_match walk_low pa_low walk_high pa_high cs priv).
Proof.
  intros cs priv tlb eff ram fault_va Hmis Hactive Hplan Hsrc_low Hwidth_low
    Hwindow_low Haccept Hallow_low Hsrc_high Hfault Hram_low Hram_high
    Hroute_low Hroute_high Hpaging Hsatp Hlegal.
  intros body Hhart Hcache Hhartid Hclint Hcontrols.
  destruct Hcontrols as [Hregions Hhtif Huser Hsse Hpbmt].
  assert (Hcontrols' : scalar_exact_board_sv39_controls 0x80000000 body).
  { constructor; assumption. }
  destruct Hfault as [Hdenied | (Hwindow_high & Hallow_high & Hnative_high)].
  - pose proof (scalar_exact_board_clint_translated_first_load_high_any_protection_fault_body
      h sys va pa_low pa_high second walk_low walk_high tlb_mid tlb'
      Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low Haccept Hallow_low
      Hsrc_high Hdenied Hram_low Hram_high Hroute_low Hroute_high Hpaging Hsatp Hlegal
      body Hhart Hcache Hhartid Hclint Hcontrols') as Hbody.
    destruct Hbody as (translated & data & devices & tread & Hmatch & Hread & Hload & Hbus & Hproj & Hrelated & Hcache' & Hframe).
    destruct Hmatch as (v & Hdata & Hdevices).
    exists translated, data, devices, tread.
    split.
    + exists v, []. split.
      * rewrite app_nil_r. exact Hdata.
      * split; [exact Hdevices | left; reflexivity].
    + exact (conj Hread (conj Hload (conj Hbus (conj Hproj
        (conj Hrelated (conj Hcache' Hframe)))))).
  - pose proof (scalar_exact_board_clint_translated_first_load_high_fault_from_walks
      h sys body va pa_low pa_high second walk_low walk_high tlb_mid tlb'
      Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low Haccept Hallow_low
      Hsrc_high Hwindow_high (fun _ => Hnative_high)
      Hram_low Hram_high Hroute_low Hroute_high Hhart Hcache Hpaging Hsatp
      Hhartid Hclint Hregions Hhtif (fun _ => Huser) Hsse Hpbmt Hlegal)
      as (mid & high & tlo & thi & tread & v & Htrans_low & Htrans_high &
        Hwalk_low & Hwalk_high & Hread & Hload & Hbus & Hrelated & Hcache' & Hframe).
    set (suffix := [scalar_clint_window_load_fault_txn pa_high W4]).
    set (served := (BusLoad pa_low W4 RData, BusOk v) : BusTxn).
    assert (Hproject_low : board_mmio_trace board [served] = [served]).
    { exact (scalar_exact_board_clint_singleton_load_projection pa_low W4 (BusOk v) Hwindow_low). }
    assert (Hproject_high : board_mmio_trace board (walk_high ++ suffix) = suffix).
    { pose proof (scalar_exact_board_clint_translated_load_fault_projection
        cs priv tlb_mid tlb' fault_va pa_high W4 walk_high ram Hsrc_high Hram_high Hwindow_high) as Hproj.
      rewrite Hallow_high in Hproj. unfold suffix. exact Hproj. }
    pose proof (scalar_successful_ram_transactions_routable board walk_low ram ram
      (scalar_direct_success_translation_load_store_trace cfg cs tlb priv AccLoad va
        walk_low pa_low tlb_mid Hsrc_low) Hram_low) as Hrequests_low.
    unfold scalar_ram_macro_requests in Hrequests_low.
    assert (Hlow_range : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) walk_low).
    { eapply Forall_impl; [|exact Hrequests_low]. intros req Hreq. exact (proj1 Hreq). }
    assert (Hproject_lowwalk : board_mmio_trace board walk_low = []).
    { exact (sail_board_ram_traffic_projects_empty 0x80000000 walk_low Hlow_range). }
    pose proof (scalar_successful_ram_transactions_routable board walk_high ram ram
      (scalar_direct_success_translation_load_store_trace cfg cs tlb_mid priv AccLoad fault_va
        walk_high pa_high tlb' Hsrc_high) Hram_high) as Hrequests_high.
    unfold scalar_ram_macro_requests in Hrequests_high.
    assert (Hhigh_range : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) walk_high).
    { eapply Forall_impl; [|exact Hrequests_high]. intros req Hreq. exact (proj1 Hreq). }
    assert (Hproject_highwalk : board_mmio_trace board walk_high = []).
    { exact (sail_board_ram_traffic_projects_empty 0x80000000 walk_high Hhigh_range). }
    assert (Hprojection : board_mmio_trace board
        (walk_low ++ served :: walk_high ++ suffix) = [served] ++ suffix).
    { change (board_mmio_trace board (walk_low ++ ([served] ++ (walk_high ++ suffix))) =
        [served] ++ suffix).
      rewrite board_mmio_trace_app, Hproject_lowwalk.
      rewrite board_mmio_trace_app, Hproject_low, Hproject_high. reflexivity. }
    exists high, (walk_low ++ served :: walk_high ++ suffix), ([served] ++ suffix), tread.
    split.
    + exists v, suffix. unfold served. repeat split; try reflexivity.
      right. reflexivity.
    + unfold ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighFaultFromWalk.handle in Hread.
      unfold ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighFaultFromWalk.cfg in Hload.
      unfold ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighFaultFromWalk.board in Hbus.
      unfold cs, priv in Hallow_high.
      rewrite Hallow_high in Hload, Hbus.
      unfold ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody.handle,
        ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody.cfg,
        ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody.board.
      exact (conj Hread (conj Hload (conj Hbus (conj Hprojection
        (conj Hrelated (conj Hcache' Hframe)))))).
Qed.

(** * Compose a successful first CLINT fragment with an independent next-page load *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintApertureAlignedLoad ScalarAccessBoardExactPmaClintAlignedLoadRegister
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstWord MemComposition RamChunks.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_accepted_first_load_response
    cs priv tlb va w len second walk pa tlb' sys sys' after later result :
  let eff := effective_priv cs priv AccLoad in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys' ->
  scalar_uniform_width pa len = W4 ->
  scalar_clint_window pa (width_bytes_Z W4) ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb' [second] later result ->
  bus_txns_step bus later sys' after ->
  exists v,
    bv_unsigned pa = 0x0200BFFC /\
    sail_clint_transaction 0x02000000 0xC0000 (BusLoad pa W4 RData) (sys_clint sys') =
      (BusOk v, sys_clint sys') /\
    let response := (BusLoad pa W4 RData, BusOk v) in
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w
      (walk ++ response :: later)
      (match result with
       | LoadOk bytes tlb'' => LoadOk (word_to_le_bytes W4 v ++ bytes) tlb''
       | LoadFault exc fault tlb'' => LoadFault exc fault tlb''
       end) /\
    bus_txns_step bus (walk ++ response :: later) sys after.
Proof.
  intros eff Hmis Hactive Hplan Htranslate Hwalk Hwidth Hwindow Haccept Hallow Hlater Hroute.
  destruct (scalar_clint_translated_accepted_first_word cfg cs priv AccLoad tlb va w len
    second walk pa tlb' Hplan Htranslate Hwidth Hwindow Haccept) as [-> [-> Hpa]].
  destruct (ScalarAccessBoardExactPmaClintApertureAlignedLoad.scalar_clint_native_load_response
    pa W4 (sys_clint sys') (scalar_clint_native_load_target_of_decoder pa W4 Hwindow Haccept))
    as [v Hresponse].
  exists v. split; [exact Hpa|]. split; [exact Hresponse|]. cbv zeta.
  split.
  - unfold load_scalar_using. rewrite Hmis.
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va W8)
      (walk ++ [(BusLoad pa W4 RData, BusOk v)] ++ later)
      (match result with
       | LoadOk bytes tlb'' => LoadOk (word_to_le_bytes W4 v ++ bytes) tlb''
       | LoadFault exc fault tlb'' => LoadFault exc fault tlb''
       end)).
    rewrite Hactive, Hplan.
    eapply ScalarReadRangesNext with (pa := pa) (attrs := pma_mmio_attrs)
      (bytes := word_to_le_bytes W4 v) (result := result).
    + exact Htranslate.
    + apply scalar_clint_window_pma; [lia | exact Hwindow | now left].
    + now right.
    + unfold scalar_physical_checks. rewrite Hwidth.
      assert (Hzero : bv_add_Z pa 0 = pa).
      { apply bv_eq. rewrite bv_add_Z_unsigned, Z.add_0_r.
        apply bv_wrap_small, bv_unsigned_in_range. }
      assert (Hodd : scalar_aligned_odd_range pa 4 = false).
      { unfold scalar_aligned_odd_range. cbn. now rewrite Bool.andb_false_r. }
      rewrite Hodd.
      change (scalar_read_chunks [] [(bv_add_Z pa 0, W4,
          pmp_check (csr_pmp cs) eff (bv_add_Z pa 0) W4 AccLoad)]
        [(BusLoad pa W4 RData, BusOk v)] (inl (word_to_le_bytes W4 v))).
      rewrite Hzero, Hallow.
      assert (Hoverlay : forall addr bytes, sbuf_overlay_bytes [] addr bytes = bytes).
      { intros addr bytes. revert addr. induction bytes as [|b bytes IH]; intros addr;
          [reflexivity|]. cbn. now rewrite IH. }
      replace (word_to_le_bytes W4 v) with
        (sbuf_overlay_bytes [] pa (word_to_le_bytes W4 v) ++ []) at 1.
      * eapply ScalarReadNext with (result := inl []). constructor.
      * now rewrite Hoverlay, app_nil_r.
    + exact Hlater.
  - eapply bus_txns_step_append; [exact Hwalk|].
    eapply BusTxns_Cons with (s1 := sys'); [|exact Hroute].
    destruct sys' as [harts rom ram clint plic uart blk sig].
    eapply Route_CLINT.
    + change (range_contains 0x02000000 0xC0000 pa W4 = true).
      now apply bool_decide_true.
    + exact Hresponse.
Qed.

Theorem scalar_exact_board_clint_translated_accepted_first_load
    cs priv tlb va w len second walk pa tlb' sys sys' after later result :
  let eff := effective_priv cs priv AccLoad in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys' ->
  scalar_uniform_width pa len = W4 ->
  scalar_clint_window pa (width_bytes_Z W4) ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb' [second] later result ->
  bus_txns_step bus later sys' after ->
  exists v,
    bv_unsigned pa = 0x0200BFFC /\
    let response := (BusLoad pa W4 RData, BusOk v) in
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w
      (walk ++ response :: later)
      (match result with
       | LoadOk bytes tlb'' => LoadOk (word_to_le_bytes W4 v ++ bytes) tlb''
       | LoadFault exc fault tlb'' => LoadFault exc fault tlb''
       end) /\
    bus_txns_step bus (walk ++ response :: later) sys after.
Proof.
  intros eff Hmis Hactive Hplan Htranslate Hwalk Hwidth Hwindow Haccept Hallow Hlater Hroute.
  destruct (scalar_exact_board_clint_translated_accepted_first_load_response
    cs priv tlb va w len second walk pa tlb' sys sys' after later result
    Hmis Hactive Hplan Htranslate Hwalk Hwidth Hwindow Haccept Hallow Hlater Hroute)
    as (v & Hpa & _ & Hresult & Hbus).
  exists v. exact (conj Hpa (conj Hresult Hbus)).
Qed.

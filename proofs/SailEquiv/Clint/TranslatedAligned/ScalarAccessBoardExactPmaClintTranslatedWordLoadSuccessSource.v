(** * Accepted native CLINT word in a translated source range *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MemComposition RamChunks SailPhysicalBus
  ScalarAccessBoardClintCheckedRead
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintAlignedLoadRegister ScalarAccessBoardExactPmaClintApertureAlignedLoad.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_clint_translated_word_load_success va pa cs priv tlb tlb' walk sys sys' :
  let eff := effective_priv cs priv AccLoad in
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  scalar_clint_window pa 4 ->
  scalar_uniform_width pa 4%nat = W4 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  bus_txns_step bus walk sys sys' ->
  exists v,
    let req := BusLoad pa W4 RData in
    sail_clint_transaction 0x02000000 0xC0000 req (sys_clint sys') =
      (BusOk v, sys_clint sys') /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, 4%nat)]
      (walk ++ [(req, BusOk v)]) (LoadOk (word_to_le_bytes W4 v) tlb') /\
    bus_txns_step bus (walk ++ [(req, BusOk v)]) sys sys'.
Proof.
  intros eff Htranslate Hwindow Hwidth Haccept Hallow Hwalk.
  pose proof (scalar_clint_native_load_target_of_decoder pa W4 Hwindow Haccept) as Htarget.
  destruct (ScalarAccessBoardExactPmaClintApertureAlignedLoad.scalar_clint_native_load_response
    pa W4 (sys_clint sys') Htarget) as (v & Hresponse).
  exists v. split; [exact Hresponse|]. split.
  - replace (walk ++ [(BusLoad pa W4 RData, BusOk v)])
      with (walk ++ [(BusLoad pa W4 RData, BusOk v)] ++ []) by now rewrite app_nil_r.
    replace (LoadOk (word_to_le_bytes W4 v) tlb')
      with (LoadOk (word_to_le_bytes W4 v ++ []) tlb') by now rewrite app_nil_r.
    eapply ScalarReadRangesNext with (pa := pa) (attrs := pma_mmio_attrs)
      (bytes := word_to_le_bytes W4 v) (result := LoadOk [] tlb').
    + exact Htranslate.
    + exact (scalar_clint_window_pma pa 4 AccLoad ltac:(lia) Hwindow (or_introl eq_refl)).
    + now right.
    + assert (Hodd : scalar_aligned_odd_range pa 4 = false).
      { unfold scalar_aligned_odd_range. cbn. now rewrite Bool.andb_false_r. }
      unfold scalar_physical_checks. rewrite Hodd, Hwidth.
      change (scalar_read_chunks [] [(bv_add_Z pa 0, W4,
          pmp_check (csr_pmp cs) eff (bv_add_Z pa 0) W4 AccLoad)]
        [(BusLoad pa W4 RData, BusOk v)] (inl (word_to_le_bytes W4 v))).
      rewrite bv_add_Z_0, Hallow.
      assert (Hoverlay : forall addr bytes, sbuf_overlay_bytes [] addr bytes = bytes).
      { intros addr bytes. revert addr. induction bytes as [|b bytes IH]; intros addr;
          [reflexivity|]. cbn. now rewrite IH. }
      replace (word_to_le_bytes W4 v) with
        (sbuf_overlay_bytes [] pa (word_to_le_bytes W4 v) ++ []) at 1.
      * eapply ScalarReadNext with (result := inl []). constructor.
      * now rewrite Hoverlay, app_nil_r.
    + constructor.
  - eapply bus_txns_step_append; [exact Hwalk|].
    eapply BusTxns_Cons with (s1 := sys'); [|constructor].
    destruct sys' as [harts rom ram clint plic uart blk sig].
    eapply Route_CLINT.
    + change (range_contains 0x02000000 0xC0000 pa W4 = true).
      now apply bool_decide_true.
    + exact Hresponse.
Qed.

(** * Exact source outcomes for aligned Bare loads intersecting CLINT *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MemComposition ScalarAccessAlignedSource
  ScalarAccessAlignedPmpDenial ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintApertureEdges
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintAlignedLoadRegister
  ScalarAccessBoardExactPmaClintAlignedLoadDeviceSource
  ScalarAccessBoardExactPmaCompressedClintWideLoadData.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Local Lemma scalar_clint_native_load_response pa w st :
  scalar_clint_native_load_target pa w ->
  exists v, sail_clint_transaction 0x02000000 0xC0000 (BusLoad pa w RData) st =
    (BusOk v, st).
Proof.
  destruct w; cbn [scalar_clint_native_load_target]; try contradiction.
  - intros (target & ->). exists (zext64 (scalar_clint_word_value target st)).
    destruct target as [|compare high].
    + cbn [scalar_clint_word_address scalar_clint_word_value].
      assert (Hzext : zext64 (bool_to_bv 32 (clint_get_msip st 0)) =
        bool_to_bv 64 (clint_get_msip st 0)).
      { destruct (clint_get_msip st 0); apply bv_eq; reflexivity. }
      rewrite Hzext. reflexivity.
    + destruct compare, high; reflexivity.
  - intros (target & ->). exists (scalar_board_clint_w8_load_value target st).
    destruct target as [[|]|]; reflexivity.
Qed.

Local Lemma scalar_clint_aligned_source_load_ok pa w cs priv tlb sys v :
  scalar_clint_window pa (width_bytes_Z w) ->
  is_aligned pa w = true ->
  translation_active cs (effective_priv cs priv AccLoad) = false ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa w AccLoad = true ->
  sail_clint_transaction 0x02000000 0xC0000 (BusLoad pa w RData) (sys_clint sys) =
    (BusOk v, sys_clint sys) ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb pa w
    [(BusLoad pa w RData, BusOk v)] (LoadOk (word_to_le_bytes w v) tlb) /\
  bus_txns_step (bus_route_step board (MasterHart 0))
    [(BusLoad pa w RData, BusOk v)] sys sys.
Proof.
  intros Hrange Halign Hbare Hallow Hresponse. split.
  - pose proof (ScalarAccessAlignedSource.scalar_aligned_remainder pa w Halign) as Hrem.
    pose proof (split_access_chunks_aligned pa w Hrem) as Hsplit.
    assert (Hpma : pma_check_access cfg pa w AccLoad false false = Some pma_mmio_attrs).
    { apply scalar_clint_window_pma; [|exact Hrange|tauto].
      destruct w; cbv [width_bytes_Z width_bytes]; lia. }
    unfold load_scalar_using. rewrite Halign, andb_false_r, Hsplit.
    rewrite <- (app_nil_r [(BusLoad pa w RData, BusOk v)]),
      <- (app_nil_r (word_to_le_bytes w v)).
    eapply LoadChunks_Step with
      (txns1 := [(BusLoad pa w RData, BusOk v)]) (txns2 := [])
      (bs1 := word_to_le_bytes w v) (tlb1 := tlb) (res2 := LoadOk [] tlb).
    + eapply LoadChunk_IoOk with (txns := []) (pa := pa)
        (attrs := pma_mmio_attrs) (rdata := v).
      * now apply TransDirect_Bare.
      * exact Hallow.
      * exact Hpma.
      * reflexivity.
      * reflexivity.
    + constructor.
  - destruct sys as [harts rom ram clint plic uart blk sig].
    econstructor; [eapply Route_CLINT|constructor].
    + change (range_contains 0x02000000 0xC0000 pa w = true).
      now apply bool_decide_true.
    + exact Hresponse.
Qed.

Theorem scalar_exact_board_clint_aperture_aligned_load pa w cs priv tlb sys :
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  is_aligned pa w = true ->
  translation_active cs (effective_priv cs priv AccLoad) = false ->
  exists txns result,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa w txns result /\
    bus_txns_step (bus_route_step board (MasterHart 0)) txns sys sys /\
    match pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa w AccLoad with
    | false => txns = [] /\ result = LoadFault ExcLoadAccessFault pa tlb
    | true =>
        match sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w with
        | None =>
            txns = [scalar_clint_window_load_fault_txn pa w] /\
            result = LoadFault ExcLoadAccessFault pa tlb
        | Some _ =>
            exists v,
              sail_clint_transaction 0x02000000 0xC0000 (BusLoad pa w RData)
                (sys_clint sys) = (BusOk v, sys_clint sys) /\
              txns = [(BusLoad pa w RData, BusOk v)] /\
              result = LoadOk (word_to_le_bytes w v) tlb
        end
    end.
Proof.
  intros Hstart Hend Halign Hbare.
  destruct (scalar_clint_aperture_intersecting_data_pma pa w AccLoad Hstart Hend (or_introl eq_refl))
    as [[Hwindow _] | [Hedge _]].
  2: { rewrite (scalar_clint_aperture_edge_crossing_unaligned pa w Hedge) in Halign.
       discriminate. }
  destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa w AccLoad) eqn:Hallow.
  - destruct (sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w)
      as [native |] eqn:Hdecode.
    + assert (Haccepted : ~ scalar_clint_native_register_rejected pa w).
      { unfold scalar_clint_native_register_rejected. congruence. }
      pose proof (scalar_clint_native_load_target_of_decoder pa w Hwindow Haccepted) as Htarget.
      destruct (scalar_clint_native_load_response pa w (sys_clint sys) Htarget) as (v & Hresponse).
      destruct (scalar_clint_aligned_source_load_ok pa w cs priv tlb sys v
        Hwindow Halign Hbare Hallow Hresponse) as [Hload Hbus].
      exists [(BusLoad pa w RData, BusOk v)], (LoadOk (word_to_le_bytes w v) tlb).
      split; [exact Hload|]. split; [exact Hbus|].
      exists v. exact (conj Hresponse (conj eq_refl eq_refl)).
    + pose proof (ScalarAccessAlignedSource.scalar_aligned_remainder pa w Halign) as Hrem.
      destruct (scalar_exact_board_clint_aligned_source_load_device_fault pa w cs priv tlb sys
        Hdecode Hwindow Hrem Hbare Hallow) as [Hload Hbus].
      exists [scalar_clint_window_load_fault_txn pa w], (LoadFault ExcLoadAccessFault pa tlb).
      exact (conj Hload (conj Hbus (conj eq_refl eq_refl))).
  - exists [], (LoadFault ExcLoadAccessFault pa tlb).
    split.
    + exact (scalar_aligned_load_pmp_denied_source translate_addr_direct cfg cs priv [] tlb tlb
        pa pa w [] Halign (TransDirect_Bare cfg cs tlb priv AccLoad pa Hbare) Hallow).
    + split; [constructor|]. exact (conj eq_refl eq_refl).
Qed.

(** * Exact aligned CLINT loads after successful address translation *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MemComposition RamChunks ScalarAccessAlignedSource
  ScalarAccessAlignedPmpDenial ScalarAccessTranslatedAlignment
  ScalarAccessBoardExactPmaClintApertureEdges
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintAlignedLoadRegister
  ScalarAccessBoardExactPmaClintAlignedLoadDeviceSource
  ScalarAccessBoardExactPmaClintApertureAlignedLoad.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_clint_translated_aligned_load va pa w cs priv tlb tlb' walk sys sys' :
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys' ->
  exists suffix result,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w (walk ++ suffix) result /\
    bus_txns_step (bus_route_step board (MasterHart 0)) suffix sys' sys' /\
    bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ suffix) sys sys' /\
    match pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa w AccLoad with
    | false => suffix = [] /\ result = LoadFault ExcLoadAccessFault va tlb'
    | true =>
        match sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w with
        | None =>
            suffix = [scalar_clint_window_load_fault_txn pa w] /\
            result = LoadFault ExcLoadAccessFault va tlb'
        | Some _ =>
            exists v,
              sail_clint_transaction 0x02000000 0xC0000 (BusLoad pa w RData)
                (sys_clint sys') = (BusOk v, sys_clint sys') /\
              suffix = [(BusLoad pa w RData, BusOk v)] /\
              result = LoadOk (word_to_le_bytes w v) tlb'
        end
    end.
Proof.
  intros Hstart Hend Halign Htranslate Hwalk.
  pose proof (translate_addr_direct_success_preserves_alignment cfg cs tlb priv AccLoad
    va walk pa tlb' w Htranslate Halign) as Hpa_align.
  destruct (scalar_clint_aperture_intersecting_data_pma pa w AccLoad Hstart Hend (or_introl eq_refl))
    as [[Hwindow Hpma] | [Hedge _]].
  2: { rewrite (scalar_clint_aperture_edge_crossing_unaligned pa w Hedge) in Hpa_align.
       discriminate. }
  pose proof (ScalarAccessAlignedSource.scalar_aligned_remainder va w Halign) as Hrem.
  pose proof (split_access_chunks_aligned va w Hrem) as Hsplit.
  destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa w AccLoad) eqn:Hallow.
  - destruct (sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w)
      as [native |] eqn:Hdecode.
    + assert (Haccepted : ~ scalar_clint_native_register_rejected pa w).
      { unfold scalar_clint_native_register_rejected. congruence. }
      pose proof (scalar_clint_native_load_target_of_decoder pa w Hwindow Haccepted) as Htarget.
      destruct (ScalarAccessBoardExactPmaClintApertureAlignedLoad.scalar_clint_native_load_response
        pa w (sys_clint sys') Htarget) as (v & Hresponse).
      set (suffix := [(BusLoad pa w RData, BusOk v)]).
      assert (Hbus : bus_txns_step (bus_route_step board (MasterHart 0)) suffix sys' sys').
      { destruct sys' as [harts rom ram clint plic uart blk sig].
        econstructor; [eapply Route_CLINT|constructor].
        - change (range_contains 0x02000000 0xC0000 pa w = true).
          now apply bool_decide_true.
        - exact Hresponse. }
      exists suffix, (LoadOk (word_to_le_bytes w v) tlb'). split.
      * unfold load_scalar_using. rewrite Halign, andb_false_r, Hsplit.
        rewrite <- (app_nil_r (walk ++ suffix)), <- (app_nil_r (word_to_le_bytes w v)).
        eapply LoadChunks_Step with
          (txns1 := walk ++ suffix) (txns2 := [])
          (bs1 := word_to_le_bytes w v) (tlb1 := tlb') (res2 := LoadOk [] tlb').
        -- eapply LoadChunk_IoOk with (txns := walk) (pa := pa)
             (attrs := pma_mmio_attrs) (rdata := v).
           ++ exact Htranslate.
           ++ exact Hallow.
           ++ exact Hpma.
           ++ reflexivity.
           ++ reflexivity.
        -- constructor.
      * split; [exact Hbus|]. split.
        -- exact (bus_txns_step_append _ _ _ _ _ _ Hwalk Hbus).
        -- exists v. exact (conj Hresponse (conj eq_refl eq_refl)).
    + set (suffix := [scalar_clint_window_load_fault_txn pa w]).
      pose proof (scalar_clint_window_rejected_load_fault_route pa w sys' Hdecode Hwindow) as Hbus.
      exists suffix, (LoadFault ExcLoadAccessFault va tlb'). split.
      * unfold load_scalar_using. rewrite Halign, andb_false_r, Hsplit.
        apply LoadChunks_Fault.
        eapply LoadChunk_BusFault with (pa := pa) (attrs := pma_mmio_attrs).
        -- exact Htranslate.
        -- exact Hallow.
        -- exact Hpma.
        -- now right.
      * split; [exact Hbus|]. split.
        -- exact (bus_txns_step_append _ _ _ _ _ _ Hwalk Hbus).
        -- exact (conj eq_refl eq_refl).
  - exists [], (LoadFault ExcLoadAccessFault va tlb'). rewrite app_nil_r.
    split.
    + exact (scalar_aligned_load_pmp_denied_source translate_addr_direct cfg cs priv [] tlb tlb'
        va pa w walk Halign Htranslate Hallow).
    + split; [constructor|]. exact (conj Hwalk (conj eq_refl eq_refl)).
Qed.

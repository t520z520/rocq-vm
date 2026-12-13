(** * Exact result and ordered bus transactions for aligned translated CLINT stores *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MemComposition RamChunks ScalarAccessPaging
  ScalarAccessTranslatedAlignment ScalarAccessBoardExactPmaClintApertureEdges
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaRoutedDeviceStoreWidthRound.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_aligned_store va pa w (source : word64) cs priv tlb tlb'
    walk sys sys_walk :
  let eff := effective_priv cs priv AccStore in
  let bytes := word_to_le_bytes w source in
  let data := le_bytes_to_word64 bytes in
  let off := bv_unsigned pa - 0x02000000 in
  let register := sail_clint_register_width 0xC0000 off w in
  let allowed := pmp_check (csr_pmp cs) eff pa w AccStore in
  let result := if allowed then
    match register with
    | Some _ => StoreOk [] tlb'
    | None => StoreFault ExcStoreAccessFault va [] tlb'
    end
    else StoreFault ExcStoreAccessFault va [] tlb' in
  let device := if allowed then
    [(BusStore pa w data, match register with Some _ => BusOk (Z_to_bv 64 0) | None => BusFault end)]
    else [] in
  let sys' := if allowed then
    match register with
    | Some native => scalar_source_clint_update sys_walk (clint_write_reg 1 (sys_clint sys_walk) off native data)
    | None => sys_walk
    end
    else sys_walk in
  is_aligned va w = true ->
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys_walk ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes (walk ++ device) result /\
  bus_txns_step bus (walk ++ device) sys sys'.
Proof.
  intros eff bytes data off register allowed result device sys' Hva Hstart Hend Htranslation Hwalk.
  pose proof (translate_addr_direct_success_preserves_alignment cfg cs tlb priv AccStore va walk pa tlb' w
    Htranslation Hva) as Hpa.
  assert (Hwidth : 0 < width_bytes_Z w) by (destruct w; reflexivity).
  assert (Hwindow : scalar_clint_window pa (width_bytes_Z w)).
  { destruct (scalar_clint_aperture_intersection_cases pa (width_bytes_Z w) Hwidth Hstart Hend)
      as [Hinside | Hedge]; [exact Hinside|].
    pose proof (scalar_clint_aperture_edge_crossing_unaligned pa w Hedge) as Hbad.
    congruence. }
  assert (Hrem : Z.rem (bv_unsigned va) (width_bytes_Z w) = 0).
  { rewrite Z.rem_mod_nonneg.
    - unfold is_aligned in Hva. exact (bool_decide_eq_true_1 _ Hva).
    - pose proof (bv_unsigned_in_range 64 va); lia.
    - exact Hwidth. }
  assert (Hpma : pma_check_access cfg pa w AccStore false false = Some pma_mmio_attrs).
  { apply scalar_clint_window_pma; [|exact Hwindow|now right].
    destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  unfold result, device, sys'.
  assert (Hshape : forall bytes txns result,
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes txns result <->
      store_chunks_using translate_addr_direct cfg cs priv [] tlb [(va, w)] bytes txns result).
  { intros. unfold store_scalar_using.
    now rewrite Hva, andb_false_r, (split_access_chunks_aligned va w Hrem). }
  destruct allowed eqn:Hallow.
  - destruct register as [native |] eqn:Hregister.
    + split.
      * apply (proj2 (Hshape _ _ _)).
        rewrite <- app_nil_r with (l := walk ++ [(BusStore pa w data, BusOk (Z_to_bv 64 0))]).
        eapply StoreChunks_Step; [|constructor]. cbv zeta.
        rewrite firstn_all2 by (unfold bytes; rewrite length_word_to_le_bytes; apply Nat.le_refl).
        eapply StoreChunk_IoOk with (pa := pa) (attrs := pma_mmio_attrs);
          [exact Htranslation|exact Hallow|exact Hpma|reflexivity|reflexivity].
      * eapply bus_txns_step_append; [exact Hwalk|].
        destruct sys_walk as [harts rom ram clint plic uart blk sig].
        econstructor; [eapply Route_CLINT|constructor].
        -- change (range_contains 0x02000000 0xC0000 pa w = true).
           apply bool_decide_true. exact Hwindow.
        -- change ((match register with
             | Some width => (BusOk (Z_to_bv 64 0), clint_write_reg 1 clint off width data)
             | None => (BusFault, clint)
             end) = (BusOk (Z_to_bv 64 0), clint_write_reg 1 clint off native data)).
           now rewrite Hregister.
    + split.
      * apply (proj2 (Hshape _ _ _)), StoreChunks_Fault. cbv zeta.
        rewrite firstn_all2 by (unfold bytes; rewrite length_word_to_le_bytes; apply Nat.le_refl).
        eapply StoreChunk_IoBusFault with (pa := pa) (attrs := pma_mmio_attrs);
          [exact Htranslation|exact Hallow|exact Hpma|reflexivity|reflexivity].
      * eapply bus_txns_step_append; [exact Hwalk|].
        destruct sys_walk as [harts rom ram clint plic uart blk sig].
        econstructor; [eapply Route_CLINT|constructor].
        -- change (range_contains 0x02000000 0xC0000 pa w = true).
           apply bool_decide_true. exact Hwindow.
        -- change ((match register with
             | Some width => (BusOk (Z_to_bv 64 0), clint_write_reg 1 clint off width data)
             | None => (BusFault, clint)
             end) = (BusFault, clint)).
           now rewrite Hregister.
  - rewrite app_nil_r. split; [|exact Hwalk].
    apply (proj2 (Hshape _ _ _)), StoreChunks_Fault. cbv zeta.
    eapply StoreChunk_PmpPmaFault with (pa := pa); [exact Htranslation|].
    now left.
Qed.

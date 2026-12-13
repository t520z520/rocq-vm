(** * A misaligned SIG store whose permission check or first device request fails *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import RamChunks BoardMmioTrace ScalarAccessSourceGeometry
  ScalarAccessFaultAddress ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultSource
  ScalarAccessBoardExactPmaTranslatedSigMisalignedStoreGeometry.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_sig_misaligned_store_fault_source
    va pa w source cs priv tlb tlb' walk sys sys' :
  let eff := effective_priv cs priv AccStore in
  let chunk := scalar_uniform_width pa (width_bytes w) in
  let checks := scalar_physical_checks cs eff AccStore pa (width_bytes w) pma_mmio_attrs in
  let denied := scalar_first_denied checks in
  let value := le_bytes_to_word64 (firstn (width_bytes chunk) (word_to_le_bytes w source)) in
  let fault := match denied with
    | Some denied_pa => scalar_fault_address va pa denied_pa | None => va
    end in
  let suffix := match denied with
    | Some _ => [] | None => [(BusStore pa chunk value, BusFault)]
    end in
  let projected := match denied with
    | Some _ => [] | None => [(BusStore pa chunk (mmio_store_word chunk value), BusFault)]
    end in
  is_aligned va w = false ->
  range_contains sail_sig_base sail_sig_size pa w = true ->
  (denied = None -> scalar_sig_native_store_target pa chunk = ScalarSigRejected) ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys' ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
    (walk ++ suffix) (StoreFault ExcStoreAccessFault fault [] tlb') /\
  bus_txns_step bus (walk ++ suffix) sys sys' /\
  board_mmio_trace board suffix = projected.
Proof.
  intros eff chunk checks denied value fault suffix projected Halign Hrange Hreject Htranslate Hwalk.
  pose proof (scalar_exact_board_sig_store_aperture_pma pa w Hrange) as Hpma.
  pose proof (scalar_translated_sig_aperture_store_single_virtual_range cfg cs priv tlb
    va walk pa tlb' w (translation_active cs eff) Htranslate Hrange) as Hplan.
  assert (Hvalue : firstn (width_bytes w) (word_to_le_bytes w source) = word_to_le_bytes w source).
  { apply firstn_all2. rewrite length_word_to_le_bytes. reflexivity. }
  unfold fault, suffix, projected, denied in *.
  destruct (scalar_first_denied checks) as [denied_pa |] eqn:Hdenied.
  - rewrite app_nil_r.
    split; [|exact (conj Hwalk eq_refl)].
    unfold store_scalar_using. rewrite Halign.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) (word_to_le_bytes w source)
      walk (StoreFault ExcStoreAccessFault (scalar_fault_address va pa denied_pa) [] tlb')).
    rewrite Hplan.
    eapply ScalarWriteRangesPmpFault with (pa := pa) (attrs := pma_mmio_attrs).
    + exact Htranslate.
    + exact Hpma.
    + exact Hdenied.
  - pose proof (Hreject eq_refl) as Htarget.
    pose proof (scalar_uniform_width_covers pa (width_bytes w)) as Hcover.
    cbv zeta in Hcover. fold chunk in Hcover.
    assert (Hpositive : (0 < width_bytes w)%nat) by (destruct w; cbv [width_bytes]; lia).
    assert (Hcount : (0 < width_bytes w / width_bytes chunk)%nat).
    { clear - Hcover Hpositive. nia. }
    assert (Hle : (width_bytes chunk <= width_bytes w)%nat).
    { clear - Hcover Hcount. nia. }
    assert (Hrequest : req_in_sail_sig_range board (BusStore pa chunk value) = true).
    { change (range_contains sail_sig_base sail_sig_size pa chunk = true).
      unfold range_contains in Hrange |- *. apply bool_decide_eq_true in Hrange.
      apply bool_decide_true. destruct Hrange as [Hbase Hend]. split; [exact Hbase|].
      unfold width_bytes_Z in *. apply Nat2Z.inj_le in Hle. clear - Hle Hend. lia. }
    assert (Hhead : exists tail, checks = (pa, chunk, true) :: tail).
    { assert (Hodd : scalar_aligned_odd_range pa (width_bytes w) = false).
      { destruct w; unfold scalar_aligned_odd_range; cbn [width_bytes]; now rewrite andb_false_r. }
      unfold checks, scalar_physical_checks. cbv beta iota zeta. fold chunk.
      rewrite Hodd.
      destruct (width_bytes w / width_bytes chunk)%nat as [|n] eqn:Hn; [lia|].
      cbn [seq map Nat.mul Z.of_nat]. rewrite bv_add_Z_0.
      unfold checks, scalar_physical_checks in Hdenied. cbv beta iota zeta in Hdenied.
      fold chunk in Hdenied. rewrite Hodd, Hn in Hdenied.
      cbn [seq map Nat.mul Z.of_nat scalar_first_denied] in Hdenied. rewrite bv_add_Z_0 in Hdenied.
      destruct (pmp_check (csr_pmp cs) eff pa chunk AccStore); [eexists; reflexivity|discriminate]. }
    split.
    + unfold store_scalar_using. rewrite Halign.
      change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
        (scalar_virtual_ranges (translation_active cs eff) va w) (word_to_le_bytes w source)
        (walk ++ [(BusStore pa chunk value, BusFault)]) (StoreFault ExcStoreAccessFault va [] tlb')).
      rewrite Hplan.
      assert (Haddr : scalar_fault_address va pa pa = va).
      { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
      rewrite <- Haddr at 2.
      eapply ScalarWriteRangesBusFault with (pa := pa) (attrs := pma_mmio_attrs)
        (ts1 := walk) (ts2 := [(BusStore pa chunk value, BusFault)]).
      * exact Htranslate.
      * exact Hpma.
      * exact Hdenied.
      * destruct Hhead as (tail & Hhead). cbv zeta. fold eff checks.
        rewrite Hhead. exists (Some pa), [(BusStore pa chunk value, BusFault)].
        split; [|split; reflexivity]. rewrite Hvalue. apply ScalarWriteIoFault.
    + assert (Hrouted : bus (BusStore pa chunk value) sys' BusFault sys').
      { destruct sys'. eapply Route_SailSig; [exact Hrequest|].
        unfold sail_sig_bus_step. now rewrite scalar_sig_native_store_decoded, Htarget. }
      split.
      * eapply bus_txns_step_append; [exact Hwalk|]. econstructor; [exact Hrouted|constructor].
      * change (board_mmio_transaction board (BusStore pa chunk value, BusFault) ++ [] =
          [(BusStore pa chunk (mmio_store_word chunk value), BusFault)]).
        unfold board_mmio_transaction, board_device_request. now rewrite Hrequest.
Qed.

(** * First translated virtual range rejected by CLINT PMA, PMP, or device decoding *)
From Stdlib Require Import List ZArith Lia Arith.PeanoNat.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import RamChunks
  ScalarAccessBoardExactPmaAddresses ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintApertureEdges ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintAlignedLoadDeviceSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Lemma scalar_clint_translated_first_load_pma_fault va pa w len rest cs priv tlb tlb' walk sys sys' :
  is_aligned va w = false ->
  translation_active cs (effective_priv cs priv AccLoad) = true ->
  scalar_virtual_ranges true va w = (va, len) :: rest ->
  0 < Z.of_nat len <= 8 ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  scalar_clint_aperture_edge_crossing pa (Z.of_nat len) ->
  bus_txns_step bus walk sys sys' ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk
    (LoadFault ExcLoadAccessFault va tlb') /\
  bus_txns_step bus walk sys sys'.
Proof.
  intros Halign Hactive Hranges Hlen Htranslation Hedge Hwalk.
  split; [|exact Hwalk].
  unfold load_scalar_using. rewrite Halign.
  change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccLoad)) va w)
    walk (LoadFault ExcLoadAccessFault va tlb')).
  rewrite Hactive, Hranges. eapply ScalarReadRangesPmaFault; [exact Htranslation|].
  exact (scalar_clint_aperture_edge_pma_denied pa (Z.of_nat len) AccLoad false false Hlen Hedge).
Qed.

Theorem scalar_clint_translated_first_load_access_fault va pa w len rest cs priv tlb tlb' walk sys sys' :
  let eff := effective_priv cs priv AccLoad in
  let chunk := scalar_uniform_width pa len in
  let allowed := pmp_check (csr_pmp cs) eff pa chunk AccLoad in
  let suffix := if allowed then [scalar_clint_window_load_fault_txn pa chunk] else [] in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = (va, len) :: rest ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  scalar_clint_window pa (Z.of_nat len) ->
  (width_bytes chunk <= len)%nat ->
  scalar_aligned_odd_range pa len = false ->
  (allowed = true -> scalar_clint_native_register_rejected pa chunk) ->
  bus_txns_step bus walk sys sys' ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w (walk ++ suffix)
    (LoadFault ExcLoadAccessFault va tlb') /\
  bus_txns_step bus suffix sys' sys' /\
  bus_txns_step bus (walk ++ suffix) sys sys'.
Proof.
  intros eff chunk allowed suffix Halign Hactive Hranges Htranslation Hwindow Hlen Hstandard Hreject Hwalk.
  assert (Hpositive : 0 < Z.of_nat len).
  { destruct chunk; cbv [width_bytes] in Hlen; lia. }
  assert (Hchunk_window : scalar_clint_window pa (width_bytes_Z chunk)).
  { unfold scalar_clint_window in *. unfold width_bytes_Z. lia. }
  assert (Hresponse : bus_txns_step bus suffix sys' sys').
  { unfold suffix. destruct allowed eqn:Hallow.
    - exact (scalar_clint_window_rejected_load_fault_route pa chunk sys' (Hreject eq_refl) Hchunk_window).
    - constructor. }
  split; [|exact (conj Hresponse (bus_txns_step_append _ _ _ _ _ _ Hwalk Hresponse))].
  unfold load_scalar_using. rewrite Halign.
  change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w)
    (walk ++ suffix) (LoadFault ExcLoadAccessFault va tlb')).
  rewrite Hactive, Hranges.
  assert (Haddr : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. rewrite Z.sub_diag.
    apply bv_eq. rewrite bv_add_Z_unsigned, Z.add_0_r.
    apply bv_wrap_small, bv_unsigned_in_range. }
  replace (LoadFault ExcLoadAccessFault va tlb')
    with (LoadFault ExcLoadAccessFault (scalar_fault_address va pa pa) tlb') by now rewrite Haddr.
  eapply ScalarReadRangesAccessFault with (pa := pa) (attrs := pma_mmio_attrs).
  - exact Htranslation.
  - exact (scalar_clint_window_pma pa (Z.of_nat len) AccLoad Hpositive Hwindow (or_introl eq_refl)).
  - now right.
  - change (scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa len pma_mmio_attrs)
      suffix (inr pa)).
    unfold scalar_physical_checks. rewrite Hstandard. cbv beta iota zeta. fold chunk.
    assert (Hcount : (0 < len / width_bytes chunk)%nat).
    { apply Nat.div_str_pos. split; [destruct chunk; cbv [width_bytes]; lia|exact Hlen]. }
    destruct (len / width_bytes chunk)%nat as [|n] eqn:Hdiv; [lia|].
    try rewrite Hdiv.
    change (scalar_read_chunks []
      ((bv_add_Z pa 0, chunk, pmp_check (csr_pmp cs) eff (bv_add_Z pa 0) chunk AccLoad) ::
       map (fun i =>
         let addr := bv_add_Z pa (Z.of_nat (i * width_bytes chunk)%nat) in
         (addr, chunk, pmp_check (csr_pmp cs) eff addr chunk AccLoad))
         (seq 1 n))
      suffix (inr pa)).
    assert (Hzero : bv_add_Z pa 0 = pa).
    { apply bv_eq. rewrite bv_add_Z_unsigned, Z.add_0_r.
      apply bv_wrap_small, bv_unsigned_in_range. }
    rewrite Hzero. fold allowed. unfold suffix.
    destruct allowed; [apply ScalarReadBusFault|apply ScalarReadDenied].
Qed.

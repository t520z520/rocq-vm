(** * An individual translated CLINT range whose first physical check faults *)
From Stdlib Require Import List ZArith Lia Arith.PeanoNat Bool.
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

Theorem scalar_exact_board_translated_clint_load_range_fault_source
    va pa len cs priv tlb tlb' walk sys sys' :
  let eff := effective_priv cs priv AccLoad in
  let chunk := scalar_uniform_width pa len in
  let odd := scalar_aligned_odd_range pa len in
  let allowed := negb odd && pmp_check (csr_pmp cs) eff pa chunk AccLoad in
  let suffix := if allowed then [scalar_clint_window_load_fault_txn pa chunk] else [] in
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  scalar_clint_window pa (Z.of_nat len) ->
  (width_bytes chunk <= len)%nat ->
  (allowed = true -> scalar_clint_native_register_rejected pa chunk) ->
  bus_txns_step bus walk sys sys' ->
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)] (walk ++ suffix)
    (LoadFault ExcLoadAccessFault va tlb') /\
  bus_txns_step bus (walk ++ suffix) sys sys'.
Proof.
  intros eff chunk odd allowed suffix Htranslation Hwindow Hlen Hreject Hroute.
  assert (Hpositive : 0 < Z.of_nat len).
  { destruct chunk; cbv [width_bytes] in Hlen; lia. }
  assert (Hchunk_window : scalar_clint_window pa (width_bytes_Z chunk)).
  { unfold scalar_clint_window in *. unfold width_bytes_Z. lia. }
  assert (Hdata : bus_txns_step bus suffix sys' sys').
  { unfold suffix. destruct allowed.
    - exact (scalar_clint_window_rejected_load_fault_route pa chunk sys' (Hreject eq_refl) Hchunk_window).
    - constructor. }
  split; [|exact (bus_txns_step_append _ _ _ _ _ _ Hroute Hdata)].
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
    unfold scalar_physical_checks. cbv beta iota zeta. fold chunk odd.
    assert (Hcount : (0 < len / width_bytes chunk)%nat).
    { apply Nat.div_str_pos. split; [destruct chunk; cbv [width_bytes]; lia|exact Hlen]. }
    destruct (len / width_bytes chunk)%nat as [|n] eqn:Hdiv; [lia|].
    cbn [seq map Nat.mul Z.of_nat]. rewrite bv_add_Z_0.
    unfold suffix, allowed. destruct odd; cbn beta iota zeta.
    + apply ScalarReadDenied.
    + destruct (pmp_check (csr_pmp cs) eff pa chunk AccLoad);
        [apply ScalarReadBusFault | apply ScalarReadDenied].
Qed.

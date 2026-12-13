(** * A single translated CLINT word load fault with its exact bus suffix *)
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


Theorem scalar_clint_translated_word_load_fault va pa cs priv tlb tlb' walk sys sys' :
  let eff := effective_priv cs priv AccLoad in
  let allowed := pmp_check (csr_pmp cs) eff pa W4 AccLoad in
  let suffix := if allowed then [scalar_clint_window_load_fault_txn pa W4] else [] in
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  scalar_clint_window pa 4 ->
  scalar_uniform_width pa 4%nat = W4 ->
  (allowed = true -> scalar_clint_native_register_rejected pa W4) ->
  bus_txns_step bus walk sys sys' ->
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, 4%nat)] (walk ++ suffix)
    (LoadFault ExcLoadAccessFault va tlb') /\
  bus_txns_step bus suffix sys' sys' /\
  bus_txns_step bus (walk ++ suffix) sys sys'.
Proof.
  intros eff allowed suffix Htranslation Hwindow Hwidth Hreject Hwalk.
  assert (Hresponse : bus_txns_step bus suffix sys' sys').
  { unfold suffix. destruct allowed eqn:Hallow.
    - exact (scalar_clint_window_rejected_load_fault_route pa W4 sys' (Hreject eq_refl) Hwindow).
    - constructor. }
  split; [|exact (conj Hresponse (bus_txns_step_append _ _ _ _ _ _ Hwalk Hresponse))].
  assert (Haddr : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
  replace (LoadFault ExcLoadAccessFault va tlb')
    with (LoadFault ExcLoadAccessFault (scalar_fault_address va pa pa) tlb') by now rewrite Haddr.
  eapply ScalarReadRangesAccessFault with (pa := pa) (attrs := pma_mmio_attrs).
  - exact Htranslation.
  - exact (scalar_clint_window_pma pa 4 AccLoad ltac:(lia) Hwindow (or_introl eq_refl)).
  - now right.
  - change (scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa 4 pma_mmio_attrs)
      suffix (inr pa)).
    assert (Hnative : scalar_aligned_odd_range pa 4 = false).
    { unfold scalar_aligned_odd_range. cbn. now rewrite Bool.andb_false_r. }
    unfold scalar_physical_checks. rewrite Hnative, Hwidth.
    change (scalar_read_chunks []
      [(bv_add_Z pa 0, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 0) W4 AccLoad)]
      suffix (inr pa)).
    rewrite bv_add_Z_0. fold allowed. unfold suffix.
    destruct allowed; [apply ScalarReadBusFault|apply ScalarReadDenied].
Qed.

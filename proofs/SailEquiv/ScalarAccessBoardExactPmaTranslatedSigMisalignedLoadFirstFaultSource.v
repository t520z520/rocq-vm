(** * A misaligned translated SIG read whose first physical request faults *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import RamChunks BoardMmioTrace ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource
  ScalarAccessBoardExactPmaTranslatedSigMisalignedLoadGeometry.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_sig_misaligned_load_first_fault_source
    va pa w cs priv tlb tlb' walk sys sys' :
  let eff := effective_priv cs priv AccLoad in
  let chunk := scalar_uniform_width pa (width_bytes w) in
  let allow := pmp_check (csr_pmp cs) eff pa chunk AccLoad in
  let suffix := if allow then [scalar_sig_load_rejected_txn pa chunk] else [] in
  is_aligned va w = false ->
  range_contains sail_sig_base sail_sig_size pa w = true ->
  (allow = true -> scalar_sig_load_register_rejected pa chunk) ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys' ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w
    (walk ++ suffix) (LoadFault ExcLoadAccessFault va tlb') /\
  bus_txns_step bus (walk ++ suffix) sys sys' /\
  board_mmio_trace board suffix = suffix.
Proof.
  intros eff chunk allow suffix Halign Hrange Hreject Htranslate Hwalk.
  pose proof (scalar_exact_board_sig_load_aperture_pma pa w Hrange) as Hpma.
  pose proof (scalar_uniform_width_covers pa (width_bytes w)) as Hcover.
  cbv zeta in Hcover. fold chunk in Hcover.
  assert (Hpositive : (0 < width_bytes w)%nat) by (destruct w; cbv [width_bytes]; lia).
  assert (Hcount : (0 < width_bytes w / width_bytes chunk)%nat).
  { clear - Hcover Hpositive. nia. }
  assert (Hle : (width_bytes chunk <= width_bytes w)%nat).
  { clear - Hcover Hcount. nia. }
  assert (Hrequest : range_contains sail_sig_base sail_sig_size pa chunk = true).
  { unfold range_contains in Hrange |- *. apply bool_decide_eq_true in Hrange.
    apply bool_decide_true. destruct Hrange as [Hbase Hend]. split; [exact Hbase|].
    unfold width_bytes_Z in *. apply Nat2Z.inj_le in Hle. clear - Hle Hend. lia. }
  assert (Hodd : scalar_aligned_odd_range pa (width_bytes w) = false).
  { destruct w; unfold scalar_aligned_odd_range; cbn [width_bytes]; now rewrite andb_false_r. }
  assert (Hdata : scalar_read_chunks []
    (scalar_physical_checks cs eff AccLoad pa (width_bytes w) pma_mmio_attrs) suffix (inr pa)).
  { unfold scalar_physical_checks. cbv beta iota zeta. fold chunk.
    rewrite Hodd.
    destruct (width_bytes w / width_bytes chunk)%nat as [|n]; [lia|].
    cbn [seq map Nat.mul Z.of_nat]. rewrite bv_add_Z_0.
    unfold suffix, allow. destruct (pmp_check (csr_pmp cs) eff pa chunk AccLoad).
    - apply ScalarReadBusFault.
    - apply ScalarReadDenied. }
  split.
  - unfold load_scalar_using. rewrite Halign.
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w)
      (walk ++ suffix) (LoadFault ExcLoadAccessFault va tlb')).
    rewrite (scalar_translated_sig_aperture_load_single_virtual_range cfg cs priv tlb
      va walk pa tlb' w _ Htranslate Hrange).
    assert (Haddr : scalar_fault_address va pa pa = va).
    { unfold scalar_fault_address. rewrite Z.sub_diag. apply bv_add_Z_0. }
    rewrite <- Haddr at 2.
    eapply ScalarReadRangesAccessFault with (pa := pa) (attrs := pma_mmio_attrs)
      (ts1 := walk) (ts2 := suffix).
    + exact Htranslate.
    + exact Hpma.
    + now right.
    + exact Hdata.
  - unfold suffix. destruct allow.
    + assert (Hrouted : bus (BusLoad pa chunk RData) sys' BusFault sys').
      { destruct sys'. eapply Route_SailSig; [exact Hrequest|].
        apply scalar_sig_load_rejected_bus_transaction, (Hreject eq_refl). }
      split.
      * eapply bus_txns_step_append; [exact Hwalk|].
        econstructor; [exact Hrouted|constructor].
      * unfold board_mmio_trace, scalar_sig_load_rejected_txn. cbn [flat_map].
        unfold board_mmio_transaction, board_device_request.
        change (req_in_sail_sig_range board (BusLoad pa chunk RData) = true) in Hrequest.
        rewrite Hrequest. reflexivity.
    + rewrite app_nil_r. exact (conj Hwalk eq_refl).
Qed.

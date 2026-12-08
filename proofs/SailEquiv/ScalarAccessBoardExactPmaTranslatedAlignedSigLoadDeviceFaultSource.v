(** * Requests for aligned translated reads of unimplemented SIG registers *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessAlignedSource ScalarAccessAlignedPmpDenial
  BoardMmioTrace MemComposition RamChunks ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Definition scalar_sig_load_register_rejected (pa : paddr) (w : AccessWidth) : Prop :=
  w = W4 -> pa <> scalar_sig_version_load_pa /\ pa <> scalar_sig_platform_load_pa.

Definition scalar_sig_load_rejected_txn (pa : paddr) (w : AccessWidth) : BusTxn :=
  (BusLoad pa w RData, BusFault).

Lemma scalar_sig_load_rejected_bus_transaction pa w s :
  scalar_sig_load_register_rejected pa w ->
  sail_sig_transaction (BusLoad pa w RData) s = (BusFault, s).
Proof.
  intro Hreject. destruct w; try reflexivity.
  destruct (Hreject eq_refl) as [Hversion Hplatform].
  unfold sail_sig_transaction.
  destruct (range_contains sail_sig_base sail_sig_size pa W4 && is_aligned pa W4);
    [|reflexivity].
  set (off := bv_unsigned pa - sail_sig_base).
  assert (Hbase : bv_unsigned scalar_sig_version_load_pa = sail_sig_base) by reflexivity.
  assert (Hnext : bv_unsigned scalar_sig_platform_load_pa = sail_sig_base + 4) by reflexivity.
  assert (Hzero : off <> 0) by (intro H; apply Hversion, bv_eq; unfold off in H; lia).
  assert (Hfour : off <> 4) by (intro H; apply Hplatform, bv_eq; unfold off in H; lia).
  destruct off as [|[p|p|]|p]; try contradiction; try reflexivity.
  destruct p; try reflexivity. destruct p; try contradiction; reflexivity.
Qed.

Lemma scalar_exact_board_sig_load_aperture_pma pa w :
  range_contains sail_sig_base sail_sig_size pa w = true ->
  pma_check_access cfg pa w AccLoad false false = Some pma_mmio_attrs.
Proof.
  intro Hrange.
  pose proof Hrange as Hbounds. unfold range_contains in Hbounds.
  apply bool_decide_eq_true in Hbounds.
  assert (Hwidth : 0 < width_bytes_Z w) by (destruct w; reflexivity).
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936).
    change (0x0C000000 <= bv_unsigned pa /\
      bv_unsigned pa + width_bytes_Z w <= 0x0C000020) in Hbounds.
    lia. }
  assert (Hregion : pma_region_contains
    (mkPMARegion (Z_to_bv 64 sail_sig_base) sail_sig_size pma_mmio_attrs)
    pa (width_bytes_Z w) = true) by exact Hrange.
  unfold pma_check_access, pma_check_range. rewrite Hvalid.
  cbn beta iota zeta.
  cbn [cfg board board_to_platform_cfg sail_rva20s64_board_config cfg_regions lookup_pma
    vb_sail_profile app].
  rewrite Hregion. reflexivity.
Qed.

Theorem scalar_exact_board_translated_aligned_sig_load_device_fault_source
    va pa w cs priv tlb tlb' walk sys sys' :
  let allow := pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa w AccLoad in
  let suffix := if allow then [scalar_sig_load_rejected_txn pa w] else [] in
  is_aligned va w = true ->
  range_contains sail_sig_base sail_sig_size pa w = true ->
  scalar_sig_load_register_rejected pa w ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys' ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w (walk ++ suffix)
    (LoadFault ExcLoadAccessFault va tlb') /\
  bus_txns_step bus (walk ++ suffix) sys sys' /\
  board_mmio_trace board suffix = suffix.
Proof.
  intros allow suffix Halign Hrange Hreject Htranslate Hwalk.
  pose proof (scalar_exact_board_sig_load_aperture_pma pa w Hrange) as Hpma.
  pose proof (ScalarAccessAlignedSource.scalar_aligned_remainder va w Halign) as Hrem.
  pose proof (split_access_chunks_aligned va w Hrem) as Hsplit.
  assert (Hrequest : req_in_sail_sig_range board (BusLoad pa w RData) = true).
  { exact Hrange. }
  unfold suffix. destruct allow eqn:Hallow.
  - split.
    + unfold load_scalar_using. rewrite Halign, andb_false_r, Hsplit.
      apply LoadChunks_Fault.
      eapply LoadChunk_BusFault with (pa := pa) (attrs := pma_mmio_attrs);
        [exact Htranslate | exact Hallow | exact Hpma | now right].
    + split.
      * eapply bus_txns_step_append; [exact Hwalk|].
        assert (Hdevice : bus (BusLoad pa w RData) sys' BusFault sys').
        { destruct sys'. eapply Route_SailSig; [exact Hrequest|].
          apply scalar_sig_load_rejected_bus_transaction, Hreject. }
        econstructor; [exact Hdevice|constructor].
      * unfold board_mmio_trace, scalar_sig_load_rejected_txn. cbn [flat_map].
        unfold board_mmio_transaction, board_device_request.
        rewrite Hrequest. reflexivity.
  - rewrite app_nil_r. split; [|exact (conj Hwalk eq_refl)].
    exact (scalar_aligned_load_pmp_denied_source translate_addr_direct cfg cs priv [] tlb tlb'
      va pa w walk Halign Htranslate Hallow).
Qed.

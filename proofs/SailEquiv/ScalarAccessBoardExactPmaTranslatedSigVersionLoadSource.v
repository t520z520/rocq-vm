(** * A successful source word at the translated SIG version register *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus MemComposition
  SigVersionFixture BoardMmioTrace RamChunks.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Definition scalar_sig_version_load_pa : paddr := Z_to_bv 64 sail_sig_base.
Definition scalar_sig_version_load_value : word64 := Z_to_bv 64 0x10001.
Definition scalar_sig_version_load_txn : BusTxn :=
  (BusLoad scalar_sig_version_load_pa W4 RData, BusOk scalar_sig_version_load_value).

Theorem scalar_exact_board_translated_sig_version_load_source va cs priv tlb tlb' walk sys sys' :
  let pa := scalar_sig_version_load_pa in
  let v := scalar_sig_version_load_value in
  let eff := effective_priv cs priv AccLoad in
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  bus_txns_step bus walk sys sys' ->
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, 4%nat)]
    (walk ++ [scalar_sig_version_load_txn]) (LoadOk (word_to_le_bytes W4 v) tlb') /\
  bus_txns_step bus (walk ++ [scalar_sig_version_load_txn]) sys sys' /\
  board_mmio_trace board [scalar_sig_version_load_txn] = [scalar_sig_version_load_txn].
Proof.
  intros pa v eff Htranslate Hallow Hwalk.
  split.
  - change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, 4%nat)]
      (walk ++ [(BusLoad pa W4 RData, BusOk v)]) (LoadOk (word_to_le_bytes W4 v) tlb')).
    replace (walk ++ [(BusLoad pa W4 RData, BusOk v)])
      with (walk ++ [(BusLoad pa W4 RData, BusOk v)] ++ []) by now rewrite app_nil_r.
    replace (LoadOk (word_to_le_bytes W4 v) tlb')
      with (LoadOk (word_to_le_bytes W4 v ++ []) tlb') by now rewrite app_nil_r.
    eapply ScalarReadRangesNext with (pa := pa) (attrs := pma_mmio_attrs)
      (bytes := word_to_le_bytes W4 v) (result := LoadOk [] tlb').
    + exact Htranslate.
    + change (pma_check_range cfg pa 4 AccLoad false false = Some pma_mmio_attrs).
      reflexivity.
    + now right.
    + assert (Hodd : scalar_aligned_odd_range pa 4 = false) by reflexivity.
      assert (Hwidth : scalar_uniform_width pa 4 = W4) by reflexivity.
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
  - split.
    + eapply bus_txns_step_append; [exact Hwalk|].
      eapply BusTxns_Cons with (s1 := sys'); [|constructor].
      exact (sail_board_version_route 0x80000000 (MasterHart 0) sys').
    + reflexivity.
Qed.

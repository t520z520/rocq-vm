(** * A short translated high fragment rejected by the SIG version register *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import RamChunks BoardMmioTrace
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition pa : paddr := scalar_sig_version_load_pa.

Lemma scalar_exact_board_short_high_sig_load_head cs eff len :
  (1 <= len <= 7)%nat ->
  len <> 4%nat ->
  let width := scalar_uniform_width pa len in
  width <> W4 /\
  exists permitted rest,
    scalar_physical_checks cs eff AccLoad pa len pma_mmio_attrs =
      (pa, width, permitted) :: rest.
Proof.
  intros Hlen Hnot width.
  assert (Hshape : width <> W4 /\ exists count, (len / width_bytes width)%nat = S count).
  { destruct len as [|[|[|[|[|[|[|[|len]]]]]]]]; try solve [lia].
    all: split; [discriminate|eexists; reflexivity]. }
  destruct Hshape as (Hwidth & count & Hcount).
  split; [exact Hwidth|].
  unfold scalar_physical_checks. fold width. rewrite Hcount.
  cbn [seq map Nat.mul Z.of_nat]. rewrite bv_add_Z_0.
  eexists _, _. reflexivity.
Qed.

Theorem scalar_exact_board_short_high_sig_load_fault_source cs priv tlb tlb' va len walk sys sys' :
  (1 <= len <= 7)%nat ->
  len <> 4%nat ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys' ->
  exists (permitted : bool) suffix,
    let width := scalar_uniform_width pa len in
    let reads := if permitted then [(BusLoad pa width RData, BusFault)] else [] in
    scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa len pma_mmio_attrs =
      (pa, width, permitted) :: suffix /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)]
      (walk ++ reads) (LoadFault ExcLoadAccessFault va tlb') /\
    bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ reads) sys sys' /\
    board_mmio_trace board reads = reads.
Proof.
  intros Hlen Hnot Hwalk Hroute.
  set (eff := effective_priv cs priv AccLoad).
  set (width := scalar_uniform_width pa len).
  destruct (scalar_exact_board_short_high_sig_load_head cs eff len Hlen Hnot)
    as (Hwidth & permitted & suffix & Hchecks).
  change (width <> W4) in Hwidth.
  exists permitted, suffix. fold width eff.
  split; [exact Hchecks|].
  set (reads := if permitted then [(BusLoad pa width RData, BusFault)] else []).
  assert (Hpma : pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some pma_mmio_attrs).
  { clear - Hlen. destruct len as [|[|[|[|[|[|[|[|len]]]]]]]]; try lia; reflexivity. }
  split.
  - assert (Htarget : scalar_fault_address va pa pa = va).
    { unfold scalar_fault_address. rewrite Z.sub_diag. apply bv_add_Z_0. }
    replace (LoadFault ExcLoadAccessFault va tlb')
      with (LoadFault ExcLoadAccessFault (scalar_fault_address va pa pa) tlb') by now rewrite Htarget.
    eapply ScalarReadRangesAccessFault; [exact Hwalk | exact Hpma | now right |].
    change (scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa len pma_mmio_attrs) reads (inr pa)).
    rewrite Hchecks. unfold reads.
    destruct permitted; constructor.
  - split.
    + eapply bus_txns_step_append; [exact Hroute|].
      unfold reads. destruct permitted; [|constructor].
      destruct sys'.
      eapply BusTxns_Cons; [eapply Route_SailSig|constructor].
      * destruct width; reflexivity.
      * destruct width; try reflexivity.
        exfalso. exact (Hwidth eq_refl).
    + unfold reads. destruct permitted; [destruct width; reflexivity|reflexivity].
Qed.

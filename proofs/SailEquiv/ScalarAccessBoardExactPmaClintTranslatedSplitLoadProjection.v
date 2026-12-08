(** * Ordered CLINT read projection with separate fetch and page-walk prefixes *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus BoardMmioTrace
  ScalarAccessBoardSourceTranslationFault ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaClintNarrowWindowSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Lemma scalar_exact_board_clint_split_read_projection fetch walk_low walk_high suffix pa value :
  board_mmio_trace board fetch = [] ->
  board_mmio_trace board walk_low = [] ->
  board_mmio_trace board walk_high = [] ->
  scalar_clint_window pa 4 ->
  board_mmio_trace board
    (fetch ++ (walk_low ++ (BusLoad pa W4 RData, BusOk value) :: walk_high ++ suffix)) =
    (BusLoad pa W4 RData, BusOk value) :: board_mmio_trace board suffix.
Proof.
  intros Hfetch Hlow Hhigh Hwindow.
  rewrite board_mmio_trace_app, Hfetch, app_nil_l.
  rewrite board_mmio_trace_app, Hlow, app_nil_l.
  change (board_mmio_trace board
    ([(BusLoad pa W4 RData, BusOk value)] ++ (walk_high ++ suffix)) =
      (BusLoad pa W4 RData, BusOk value) :: board_mmio_trace board suffix).
  transitivity (board_mmio_trace board [(BusLoad pa W4 RData, BusOk value)] ++
    board_mmio_trace board (walk_high ++ suffix)).
  - exact (board_mmio_trace_app board [(BusLoad pa W4 RData, BusOk value)]
      (walk_high ++ suffix)).
  - pose proof (scalar_exact_board_clint_singleton_load_projection
      pa W4 (BusOk value) Hwindow) as Hread.
    change (board_mmio_trace board [(BusLoad pa W4 RData, BusOk value)] =
      [(BusLoad pa W4 RData, BusOk value)]) in Hread.
    rewrite Hread. now rewrite board_mmio_trace_app, Hhigh.
Qed.

Lemma scalar_exact_board_failed_load_walk_projects_no_mmio cs priv tlb va walk exc ram :
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransFault exc) ->
  bus_txns_step ram_bus walk ram ram ->
  board_mmio_trace board walk = [].
Proof.
  intros Htranslate Hwalk.
  pose proof (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb
    priv AccLoad va walk exc ram (conj eq_refl (Z.le_refl 0x80000000))
    Htranslate Hwalk) as Hsuccess.
  pose proof (scalar_successful_ram_transactions_routable board walk ram ram Hsuccess Hwalk)
    as Hrequests.
  apply sail_board_ram_traffic_projects_empty.
  eapply Forall_impl; [|exact Hrequests].
  intros txn Hrequest. exact (proj1 Hrequest).
Qed.

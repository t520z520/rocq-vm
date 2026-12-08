(** * MMIO projection after a successful RAM page walk *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions decidable.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Lemma scalar_exact_board_data_walk_projects_no_mmio cs priv tlb tlb' va pa access walk ram :
  translate_addr_direct cfg cs tlb priv access va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  board_mmio_trace board walk = [].
Proof.
  intros Htranslation Hwalk.
  pose proof (scalar_direct_success_translation_load_store_trace cfg cs tlb priv access va walk pa tlb'
    Htranslation) as Hsuccessful.
  pose proof (scalar_successful_ram_transactions_routable board walk ram ram Hsuccessful Hwalk) as Hrequests.
  apply sail_board_ram_traffic_projects_empty.
  eapply Forall_impl; [|exact Hrequests].
  intros txn Hrequest. exact (proj1 Hrequest).
Qed.

Lemma scalar_exact_board_translated_data_mmio_suffix
    cs priv tlb tlb' va pa access walk suffix ram :
  translate_addr_direct cfg cs tlb priv access va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  board_mmio_trace board (walk ++ suffix) = board_mmio_trace board suffix.
Proof.
  intros Htranslation Hwalk.
  rewrite board_mmio_trace_app.
  rewrite (scalar_exact_board_data_walk_projects_no_mmio cs priv tlb tlb' va pa access walk ram
    Htranslation Hwalk).
  reflexivity.
Qed.

Lemma scalar_exact_board_clint_singleton_load_projection pa w response :
  scalar_clint_window pa (width_bytes_Z w) ->
  board_mmio_trace board [(BusLoad pa w RData, response)] = [(BusLoad pa w RData, response)].
Proof.
  intros Hrange.
  cbn [board_mmio_trace flat_map board_mmio_transaction].
  assert (Hdevice : board_device_request board (BusLoad pa w RData) = true).
  { unfold board_device_request. apply Bool.orb_true_iff. right.
    change (range_contains 0x02000000 0xC0000 pa w = true).
    apply bool_decide_true. exact Hrange. }
  now rewrite Hdevice.
Qed.

Lemma scalar_exact_board_clint_singleton_store_projection pa w (data : word64) response :
  scalar_clint_window pa (width_bytes_Z w) ->
  board_mmio_trace board [(BusStore pa w data, response)] =
    [(BusStore pa w (mmio_store_word w data),
      match response with BusOk _ => BusOk (Z_to_bv 64 0) | BusFault => BusFault end)].
Proof.
  intros Hrange.
  cbn [board_mmio_trace flat_map board_mmio_transaction].
  assert (Hdevice : board_device_request board (BusStore pa w data) = true).
  { unfold board_device_request. apply Bool.orb_true_iff. right.
    change (range_contains 0x02000000 0xC0000 pa w = true).
    apply bool_decide_true. exact Hrange. }
  rewrite Hdevice. destruct response; reflexivity.
Qed.

Theorem scalar_exact_board_clint_translated_store_fault_projection
    cs priv tlb tlb' va pa w (source : word64) walk ram :
  let allowed := pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa w AccStore in
  let data_trace := if allowed then [scalar_clint_window_store_fault_txn pa w source] else [] in
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  scalar_clint_window pa (width_bytes_Z w) ->
  board_mmio_trace board (walk ++ data_trace) =
    if allowed then [(BusStore pa w (mmio_store_word w (le_bytes_to_word64 (word_to_le_bytes w source))), BusFault)]
    else [].
Proof.
  intros allowed data_trace Htranslation Hwalk Hrange.
  rewrite (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb' va pa AccStore
    walk data_trace ram Htranslation Hwalk).
  unfold data_trace. destruct allowed; [|reflexivity].
  unfold scalar_clint_window_store_fault_txn.
  now apply scalar_exact_board_clint_singleton_store_projection.
Qed.

Theorem scalar_exact_board_clint_translated_load_fault_projection
    cs priv tlb tlb' va pa w walk ram :
  let allowed := pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa w AccLoad in
  let data_trace := if allowed then [scalar_clint_window_load_fault_txn pa w] else [] in
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  scalar_clint_window pa (width_bytes_Z w) ->
  board_mmio_trace board (walk ++ data_trace) = data_trace.
Proof.
  intros allowed data_trace Htranslation Hwalk Hrange.
  rewrite (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb' va pa AccLoad
    walk data_trace ram Htranslation Hwalk).
  unfold data_trace. destruct allowed; [|reflexivity].
  unfold scalar_clint_window_load_fault_txn.
  now apply scalar_exact_board_clint_singleton_load_projection.
Qed.

Lemma scalar_exact_board_data_walk_routes cs priv tlb tlb' va pa access walk sys :
  scalar_source_single_hart sys ->
  translate_addr_direct cfg cs tlb priv access va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys.
Proof.
  intros Hsupport Htranslation Hram.
  pose proof (scalar_direct_success_translation_load_store_trace cfg cs tlb priv access va walk pa tlb'
    Htranslation) as Hsuccess.
  pose proof (scalar_successful_ram_transactions_routable board walk (sys_ram sys) (sys_ram sys)
    Hsuccess Hram) as Hrequests.
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 walk sys (sys_ram sys)
    Hsupport Hrequests Hram) as Hroute.
  replace (scalar_source_board_ram sys (sys_ram sys)) with sys in Hroute
    by (destruct sys; reflexivity).
  exact Hroute.
Qed.

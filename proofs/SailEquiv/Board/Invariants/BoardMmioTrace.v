(** * Synchronous device transactions at the Sail board boundary *)
From Stdlib Require Import List ZArith Bool Lia.
From stdpp Require Import base decidable bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.Machine Require Import Virt.

Import ListNotations.
Open Scope Z_scope.

Definition board_device_request (cfg : VirtBoardConfig) (req : BusReq) : bool :=
  req_in_sail_sig_range cfg req || req_in_range (vb_clint_base cfg) (vb_clint_size cfg) req.

Definition mmio_store_word (width : AccessWidth) (data : word64) : word64 :=
  Z_to_bv 64 (bv_unsigned data mod 2 ^ (8 * width_bytes_Z width)).

Definition board_mmio_transaction (cfg : VirtBoardConfig) (txn : BusTxn) : list BusTxn :=
  let '(req, resp) := txn in
  if board_device_request cfg req then
    match req, resp with
    | BusStore pa w data, BusOk _ => [(BusStore pa w (mmio_store_word w data), BusOk (Z_to_bv 64 0))]
    | BusStore pa w data, BusFault => [(BusStore pa w (mmio_store_word w data), BusFault)]
    | _, _ => [txn]
    end
  else [].

Definition board_mmio_trace (cfg : VirtBoardConfig) : list BusTxn -> list BusTxn :=
  flat_map (board_mmio_transaction cfg).

Lemma board_mmio_trace_app cfg prefix suffix :
  board_mmio_trace cfg (prefix ++ suffix) =
  board_mmio_trace cfg prefix ++ board_mmio_trace cfg suffix.
Proof. apply flat_map_app. Qed.

Local Lemma device_range_below_ram_is_disjoint base length pa w :
  base + length < 0x80000000 -> 0x80000000 <= bv_unsigned pa ->
  range_contains base length pa w = false.
Proof.
  intros Hlimit Hram. unfold range_contains. apply bool_decide_eq_false_2.
  intros [_ Hend].
  assert (0 < width_bytes_Z w) by (destruct w; reflexivity).
  lia.
Qed.

Lemma sail_board_ram_request_has_no_device_address size req :
  req_in_range 0x80000000 size req = true ->
  board_device_request (sail_rva20s64_board_config size) req = false.
Proof.
  destruct req as [pa w kind | pa w data | pa w op data]; intro Hram;
    change (range_contains 0x80000000 size pa w = true) in Hram;
    unfold range_contains in Hram; apply bool_decide_eq_true_1 in Hram as [Hbase _];
    change (range_contains sail_sig_base sail_sig_size pa w ||
      range_contains 0x02000000 0xC0000 pa w = false)%bool;
    apply orb_false_iff; split; apply device_range_below_ram_is_disjoint;
    first [exact Hbase | reflexivity].
Qed.

Lemma sail_board_ram_traffic_projects_empty size ts :
  Forall (fun t => req_in_range 0x80000000 size (fst t) = true) ts ->
  board_mmio_trace (sail_rva20s64_board_config size) ts = [].
Proof.
  induction 1 as [|[req resp] ts Hram Hts IH]; [reflexivity |].
  cbn [board_mmio_trace flat_map board_mmio_transaction].
  rewrite sail_board_ram_request_has_no_device_address by exact Hram.
  exact IH.
Qed.

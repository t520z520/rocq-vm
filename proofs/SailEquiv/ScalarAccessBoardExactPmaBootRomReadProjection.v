(** * Boot ROM traffic is outside the CLINT and SIG apertures *)
From Stdlib Require Import List ZArith Bool Lia.
From stdpp Require Import base decidable bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_exact_board_rom_request_has_no_device_address size req :
  req_in_range 0x1000 0x1000 req = true ->
  board_device_request (sail_rva20s64_board_config size) req = false.
Proof.
  destruct req as [pa w kind | pa w data | pa w op data]; intro Hrom;
    change (range_contains 0x1000 0x1000 pa w = true) in Hrom;
    unfold range_contains in Hrom;
    apply bool_decide_eq_true_1 in Hrom as [_ Hend];
    change (range_contains sail_sig_base sail_sig_size pa w ||
      range_contains 0x02000000 0xC0000 pa w = false)%bool;
    apply orb_false_iff; split; unfold range_contains;
    apply bool_decide_eq_false_2; intros [Hstart _]; unfold sail_sig_base in Hstart;
    assert (0 < width_bytes_Z w) by (destruct w; reflexivity); lia.
Qed.

Lemma scalar_exact_board_rom_traffic_projects_empty size ts :
  Forall (fun t => req_in_range 0x1000 0x1000 (fst t) = true) ts ->
  board_mmio_trace (sail_rva20s64_board_config size) ts = [].
Proof.
  induction 1 as [|[req resp] ts Hrom Hts IH]; [reflexivity|].
  cbn [board_mmio_trace flat_map board_mmio_transaction].
  rewrite scalar_exact_board_rom_request_has_no_device_address by exact Hrom.
  exact IH.
Qed.

Lemma scalar_exact_board_rom_slave_reads_project_empty size ts rom rom' :
  Forall (fun t => exists pa w value, t = (BusLoad pa w RData, BusOk value)) ts ->
  bus_txns_step (ram_bus_step 0x1000 0x1000) ts rom rom' ->
  board_mmio_trace (sail_rva20s64_board_config size) ts = [].
Proof.
  intros Hreads Hbus. apply scalar_exact_board_rom_traffic_projects_empty.
  induction Hbus as [state | req resp rest before mid after Hhead Htail IH].
  - constructor.
  - inversion Hreads as [|txn tail Htxn Hread_tail]; subst.
    destruct Htxn as (pa & w & value & Htxn). inversion Htxn; subst.
    constructor; [|exact (IH Hread_tail)].
    inversion Hhead; assumption.
Qed.

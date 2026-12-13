(** Route-level fact: a successful request at or above the RAM base cannot
    fall back to another QEMU virt device on the exact Sail board. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.Machine Require Import Virt.

Open Scope Z_scope.

Local Definition exact_board := sail_rva20s64_board_config 0x80000000.

Local Definition req_addr (req : BusReq) : paddr :=
  match req with
  | BusLoad a _ _ | BusStore a _ _ | BusAMO a _ _ _ => a
  end.

Local Lemma req_range_below req base size :
  base + size <= 0x80000000 ->
  0x80000000 <= bv_unsigned (req_addr req) ->
  req_in_range base size req = false.
Proof.
  intros Htop Hlow. destruct req as [a w k | a w d | a w op d];
    change (0x80000000 <= bv_unsigned a) in Hlow;
    change (bool_decide (base <= bv_unsigned a /\
      bv_unsigned a + width_bytes_Z w <= base + size) = false);
    apply bool_decide_eq_false_2; intros [_ Hupper];
    assert (Hwidth : 0 < width_bytes_Z w) by (destruct w; reflexivity); lia.
Qed.

Local Lemma exact_board_device_range_excludes req :
  0x80000000 <= bv_unsigned (req_addr req) ->
  req_in_range (vb_rom_base exact_board) (vb_rom_size exact_board) req = false /\
  req_in_range (vb_clint_base exact_board) (vb_clint_size exact_board) req = false /\
  req_in_range (vb_plic_base exact_board) (vb_plic_size exact_board) req = false /\
  req_in_range (vb_uart_base exact_board) (vb_uart_size exact_board) req = false /\
  req_in_range (vb_blk_base exact_board) (vb_blk_size exact_board) req = false /\
  req_in_sail_sig_range exact_board req = false.
Proof.
  intros Hlow. unfold exact_board, sail_rva20s64_board_config in *.
  cbn [vb_rom_base vb_rom_size vb_clint_base vb_clint_size vb_plic_base
    vb_plic_size vb_uart_base vb_uart_size vb_blk_base vb_blk_size
    vb_sail_profile] in *.
  repeat apply conj.
  all: try solve [apply req_range_below; [cbn; lia | exact Hlow]].
  unfold req_in_sail_sig_range, sail_sig_base, sail_sig_size.
  cbn [vb_sail_profile].
  apply req_range_below; [lia | exact Hlow].
Qed.

Theorem scalar_exact_board_successful_routed_request_low_bound_is_ram req resp sys sys' :
  bus_route_step exact_board (MasterHart 0%nat) req sys resp sys' ->
  resp <> BusFault ->
  0x80000000 <=
      bv_unsigned (req_addr req) ->
  req_in_range (vb_ram_base exact_board) (vb_ram_size exact_board) req = true.
Proof.
  intros Hroute Hsuccess Hlow.
  pose proof (exact_board_device_range_excludes req Hlow) as Hdevices.
  inversion Hroute; subst; try assumption.
  all: destruct Hdevices as (Hrom & Hdevices).
  all: destruct Hdevices as (Hclint & Hdevices).
  all: destruct Hdevices as (Hplic & Hdevices).
  all: destruct Hdevices as (Huart & Hdevices).
  all: destruct Hdevices as (Hblk & Hsig).
  all: try congruence.
  all: exfalso; apply Hsuccess; reflexivity.
Qed.

Theorem scalar_exact_board_successful_routed_trace_low_bounds_are_ram
    txns sys sys' :
  bus_txns_step (bus_route_step exact_board (MasterHart 0%nat)) txns sys sys' ->
  Forall (fun txn => snd txn <> BusFault /\
    0x80000000 <= bv_unsigned (req_addr (fst txn))) txns ->
  Forall (fun txn =>
    req_in_range (vb_ram_base exact_board) (vb_ram_size exact_board)
      (fst txn) = true) txns.
Proof.
  intros Hroute. induction Hroute as [sys | req resp rest sys mid last Hstep Hrest IH].
  - intros _. constructor.
  - intros Hrequests. inversion Hrequests as [| ? ? Hrequest Htail]; subst.
    destruct Hrequest as [Hsuccess Hlow].
    constructor.
    + exact (scalar_exact_board_successful_routed_request_low_bound_is_ram
        req resp sys mid Hstep Hsuccess Hlow).
    + exact (IH Htail).
Qed.

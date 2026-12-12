(** Generic exact-board inversion for any routed RAM request, followed by a
    transaction-list inverse for traces whose requests stay in RAM.  This
    covers loads, stores, and AMOs; response and memory contents remain those
    of the direct RAM relation. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_access_outside_low_aperture base size req :
  base + size < 0x80000000 ->
  req_in_range 0x80000000 (bv_modulus 64) req = true ->
  req_in_range base size req = false.
Proof.
  intros Htop Hram.
  destruct req as [pa w kind | pa w data | pa w op data];
    cbn [req_in_range] in *; unfold range_contains in *;
    apply bool_decide_false;
    apply bool_decide_eq_true_1 in Hram as [Hlo _];
    intros [_ Hhi];
    assert (0 < width_bytes_Z w) by (destruct w; vm_compute; reflexivity);
    lia.
Qed.

Lemma scalar_board_ram_routed_access_inverts `{FloatOps}
    (board : VirtBoardConfig) (sys sys' : SysState)
    req response :
  req_in_range (vb_ram_base board) (vb_ram_size board) req = true ->
  req_in_range (vb_rom_base board) (vb_rom_size board) req = false ->
  req_in_range (vb_clint_base board) (vb_clint_size board) req = false ->
  req_in_range (vb_plic_base board) (vb_plic_size board) req = false ->
  req_in_range (vb_uart_base board) (vb_uart_size board) req = false ->
  req_in_range (vb_blk_base board) (vb_blk_size board) req = false ->
  req_in_sail_sig_range board req = false ->
  bus_route_step board (MasterHart 0) req sys response sys' ->
  exists ram',
    ram_bus_step (vb_ram_base board) (vb_ram_size board) req
      (sys_ram sys) response ram' /\ sys_ram sys' = ram'.
Proof.
  intros Hram Hrom Hclint Hplic Huart Hblk Hsig Hroute.
  inversion Hroute; subst; try congruence.
  eexists; split; eassumption || reflexivity.
Qed.

Lemma scalar_exact_board_ram_route_exclusions ram_size req :
  0 < ram_size <= 0x80000000 ->
  req_in_range 0x80000000 ram_size req = true ->
  req_in_range 0x1000 0x1000 req = false /\
  req_in_range 0x02000000 0xC0000 req = false /\
  req_in_range 0 0 req = false /\
  req_in_sail_sig_range (sail_rva20s64_board_config ram_size) req = false.
Proof.
  intros Hsize Hram.
  assert (Hupper : req_in_range 0x80000000 (bv_modulus 64) req = true).
  { destruct req as [addr width kind | addr width data | addr width op data];
      cbn [req_in_range vb_ram_base vb_ram_size sail_rva20s64_board_config] in *;
      unfold range_contains in *;
      apply bool_decide_eq_true_1 in Hram as [Hlo Hend];
      apply bool_decide_true; split; try exact Hlo;
      change (bv_unsigned addr + width_bytes_Z width <=
        0x80000000 + 18446744073709551616); lia. }
  assert (Hsig : req_in_sail_sig_range (sail_rva20s64_board_config ram_size)
      req = false).
  { unfold req_in_sail_sig_range.
    cbn [sail_rva20s64_board_config vb_sail_profile].
    unfold sail_sig_base, sail_sig_size.
    apply scalar_access_outside_low_aperture; [lia|exact Hupper]. }
  repeat split; try exact Hsig.
  all: apply scalar_access_outside_low_aperture; [lia|exact Hupper].
Qed.

Theorem scalar_exact_board_ram_routed_access_inverts `{FloatOps}
    ram_size (sys sys' : SysState) req response :
  0 < ram_size <= 0x80000000 ->
  req_in_range (vb_ram_base (sail_rva20s64_board_config ram_size))
    (vb_ram_size (sail_rva20s64_board_config ram_size)) req = true ->
  bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0)
    req sys response sys' ->
  exists ram',
    ram_bus_step 0x80000000 ram_size req (sys_ram sys) response ram' /\
    sys_ram sys' = ram'.
Proof.
  intros Hsize Hram Hroute.
  destruct (scalar_exact_board_ram_route_exclusions ram_size req Hsize Hram)
    as (Hrom & Hclint & Hzero & Hsig).
  assert (Hplic : req_in_range 0 0 req = false) by exact Hzero.
  assert (Huart : req_in_range 0 0 req = false) by exact Hzero.
  assert (Hblk : req_in_range 0 0 req = false) by exact Hzero.
  exact (scalar_board_ram_routed_access_inverts
    (sail_rva20s64_board_config ram_size) sys sys' req response
    Hram Hrom Hclint Hplic Huart Hblk Hsig Hroute).
Qed.

(** Invert an entire exact-board trace whose requests all fall in RAM.  This
    is the backward-matching seam for direct RAM access sequences; it threads
    RAM contents through stores and AMOs and does not erase router snooping
    effects on the non-RAM system fields. *)
Theorem scalar_exact_board_ram_routed_access_trace_inverts `{FloatOps}
    ram_size (sys sys' : SysState) txns :
  0 < ram_size <= 0x80000000 ->
  Forall (fun txn => req_in_range
    (vb_ram_base (sail_rva20s64_board_config ram_size))
    (vb_ram_size (sail_rva20s64_board_config ram_size)) (fst txn) = true) txns ->
  bus_txns_step (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
    txns sys sys' ->
  exists ram',
    bus_txns_step (ram_bus_step 0x80000000 ram_size) txns (sys_ram sys) ram' /\
    sys_ram sys' = ram'.
Proof.
  intros Hsize Hrequests Hroute.
  revert Hrequests.
  induction Hroute as [sys0 | req resp rest sys0 sys1 sys2 Hhead Htail IH];
    intros Hrequests.
  - exists (sys_ram sys0). split; [constructor|reflexivity].
  - inversion Hrequests as [|[req' resp'] rest' Hreq Hrest]; subst.
    cbn [fst] in Hreq.
    destruct (scalar_exact_board_ram_routed_access_inverts
      ram_size sys0 sys1 req resp Hsize Hreq Hhead)
      as [ram1 [Hram1 Hram_frame]].
    destruct (IH Hrest) as [ram_final [Hram_tail Hfinal_frame]].
    rewrite Hram_frame in Hram_tail.
    exists ram_final. split.
    + econstructor; [exact Hram1|].
      exact Hram_tail.
    + exact Hfinal_frame.
Qed.

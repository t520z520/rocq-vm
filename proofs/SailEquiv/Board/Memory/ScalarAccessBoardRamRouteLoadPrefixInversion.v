(** Invert an arbitrary exact-board routed prefix made only of successful
    in-RAM reads.  In particular this normalizes page-walk plus instruction
    fetch prefixes without expanding each transaction at call sites. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardRamRouteLoadInversion
  ScalarAccessSourceFetchReadPrefix ScalarAccessBoardRamRouteLoadResponseFrame.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_routed_load_prefix_inverts `{FloatOps}
    ram_size (sys sys' : SysState) txns :
  0 < ram_size <= 0x80000000 ->
  Forall (fun txn =>
    ram_load_transaction txn /\
    req_in_range (vb_ram_base (sail_rva20s64_board_config ram_size))
      (vb_ram_size (sail_rva20s64_board_config ram_size)) (fst txn) = true /\
    exists value, snd txn = BusOk value)
    txns ->
  bus_txns_step (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
    txns sys sys' ->
  bus_txns_step (ram_bus_step 0x80000000 ram_size) txns (sys_ram sys) (sys_ram sys').
Proof.
  intros Hsize Hloads Hroute.
  revert Hloads.
  induction Hroute as [sys0 | req resp rest sys0 sys1 sys2 Hhead Htail IH];
    intros Hloads.
  - inversion Hloads; subst. constructor.
  - inversion Hloads as [|[req' resp'] rest' Hthis Hrest]; subst.
    destruct Hthis as [Hload [Hram [value Hresp]]].
    destruct req as [addr width kind | addr width data | addr width op data];
      cbn [ScalarAccessSourceFetchReadPrefix.ram_load_transaction fst] in Hload;
      try contradiction.
    cbn [fst snd] in Hresp. subst resp.
    destruct (scalar_exact_board_ram_routed_load_inverts
      ram_size sys0 sys1 addr width kind value Hsize Hram Hhead)
      as (ram1 & Hram_step & Hsysram).
    assert (Hram_same : ram1 = sys_ram sys0).
    { inversion Hram_step; reflexivity. }
    rewrite Hram_same in Hsysram, Hram_step.
    econstructor.
    + exact Hram_step.
    + rewrite <- Hsysram. eapply IH. exact Hrest.
Qed.

(** An exact-board load inside RAM succeeds and leaves the board unchanged.
    Applying that fact at each prefix element lets the response and frame
    come from the actual route rather than the prefix certificate. *)
Theorem scalar_exact_board_routed_load_prefix_frame `{FloatOps}
    ram_size (sys sys' : SysState) txns :
  0 < ram_size <= 0x80000000 ->
  Forall (fun txn =>
    ram_load_transaction txn /\
    req_in_range (vb_ram_base (sail_rva20s64_board_config ram_size))
      (vb_ram_size (sail_rva20s64_board_config ram_size)) (fst txn) = true)
    txns ->
  bus_txns_step (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
    txns sys sys' ->
  sys' = sys /\
  bus_txns_step (ram_bus_step 0x80000000 ram_size) txns (sys_ram sys) (sys_ram sys).
Proof.
  intros Hsize Hloads Hroute.
  revert Hloads.
  induction Hroute as [sys0 | req resp rest sys0 sys1 sys2 Hhead Htail IH];
    intros Hloads.
  - split; constructor.
  - inversion Hloads as [|[req' resp'] rest' Hthis Hrest]; subst.
    destruct Hthis as [Hload Hrange].
    destruct req as [addr width kind | addr width data | addr width op data];
      cbn [ram_load_transaction fst] in Hload; try contradiction.
    destruct (scalar_exact_board_ram_routed_load_response_frame
      ram_size sys0 sys1 addr width kind resp Hsize Hrange Hhead)
      as [Hresponse Hframe].
    subst resp sys1.
    destruct (IH Hrest) as [Hfinal Hram_tail].
    split; [exact Hfinal|].
    econstructor.
    + apply Ram_Load. exact Hrange.
    + exact Hram_tail.
Qed.

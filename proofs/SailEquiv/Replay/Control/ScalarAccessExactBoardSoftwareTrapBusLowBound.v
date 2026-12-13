(** On the exact board, a software-trap routed event above the device apertures
    consists entirely of in-range RAM requests. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceSoftwareTrapBusResponses
  ScalarAccessExactBoardStoreRouteLowBound.

Open Scope Z_scope.

Local Definition exact_board := sail_rva20s64_board_config 0x80000000.
Local Definition req_addr := ScalarAccessExactBoardStoreRouteLowBound.req_addr.

Theorem scalar_exact_board_software_trap_bus_low_bound_is_ram `{FloatOps}
    cfg irqs mtime h h' txns cause value sys sys' :
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HTrap false cause value, HBus txns) h' ->
  (cause = 3 \/ cause = 8 \/ cause = 9 \/ cause = 11) ->
  bus_txns_step (bus_route_step exact_board (MasterHart 0%nat)) txns sys sys' ->
  Forall (fun txn => 0x80000000 <= bv_unsigned (req_addr (fst txn))) txns ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) txns.
Proof.
  intros Hstep Hcause Hroute Hlow.
  pose proof (scalar_source_software_trap_bus_trace_no_fault _ _ _ _ _ _ _ _ Hstep Hcause)
    as Hsuccess.
  eapply scalar_exact_board_successful_routed_trace_low_bounds_are_ram;
    [exact Hroute|].
  clear Hroute Hstep.
  revert Hlow.
  induction Hsuccess as [|txn tail Hok Hsuccess IH]; intros Hlow.
  - constructor.
  - inversion Hlow; subst. constructor.
    + split; assumption.
    + now apply IH.
Qed.

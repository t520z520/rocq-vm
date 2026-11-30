From Stdlib Require Import ZArith List Bool.
From stdpp Require Import base numbers bitvector.definitions.
From RocqVM.Base Require Import Types.

Import ListNotations.
Open Scope Z_scope.

(** * Unified Relational Bus Interface

    Both Loads and Stores (as well as AMOs) are modeled uniformly as
    state-transition relations so MMIO reads with side effects (e.g., UART RBR
    pop, PLIC claim) and RAM share a single bus abstraction. *)

Inductive BusReq : Type :=
| BusLoad  (addr : paddr) (width : AccessWidth) (kind : ReadKind)
| BusStore (addr : paddr) (width : AccessWidth) (data : word64)
| BusAMO   (addr : paddr) (width : AccessWidth) (op : AmoOp) (data : word64).

Inductive BusResp : Type :=
| BusOk    (rdata : word64)
| BusFault.

(** A bus transaction pairs a request with the response observed on the bus. *)
Definition BusTxn : Type := BusReq * BusResp.

(** Uniform relational signature implemented by every bus slave (RAM and MMIO). *)
Definition BusSlaveRel (S : Type) : Type :=
  BusReq -> S -> BusResp -> S -> Prop.

(** Sequential execution of a list of bus transactions against a slave/bus. *)
Inductive bus_txns_step {S : Type} (step : BusSlaveRel S)
  : list BusTxn -> S -> S -> Prop :=
| BusTxns_Nil s :
    bus_txns_step step [] s s
| BusTxns_Cons req resp rest s0 s1 s2 :
    step req s0 resp s1 ->
    bus_txns_step step rest s1 s2 ->
    bus_txns_step step ((req, resp) :: rest) s0 s2.

(** Does a bus request perform a write to memory (used for LR/SC snooping)? *)
Definition bus_req_write_range (req : BusReq) : option (paddr * Z) :=
  match req with
  | BusLoad _ _ _     => None
  | BusStore a w _    => Some (a, width_bytes_Z w)
  | BusAMO a w _ _    => Some (a, width_bytes_Z w)
  end.

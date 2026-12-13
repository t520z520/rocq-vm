(** * Determinism of successful and faulting source scalar read plans *)
From Stdlib Require Import List ZArith Program.Equality.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceTranslationDeterminism
  ScalarAccessSourceFetchReadPrefix.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_ram_read_run_head base size pa w kind ram reply rest final :
  bus_txns_step (ram_bus_step base size) ((BusLoad pa w kind, reply) :: rest) ram final ->
  reply = (if range_contains base size pa w
    then BusOk (le_bytes_to_word64 (mem_read_bytes ram pa (width_bytes w)))
    else BusFault) /\
  bus_txns_step (ram_bus_step base size) rest ram final.
Proof. exact (scalar_ram_load_trace_head base size pa w kind ram reply rest final). Qed.

(** Chunk outcomes include PMP-denied and bus-fault addresses. *)
Theorem scalar_read_chunks_ram_result_deterministic base size sbuf checks
    reads1 reads2 result1 result2 ram :
  scalar_read_chunks sbuf checks reads1 result1 ->
  scalar_read_chunks sbuf checks reads2 result2 ->
  bus_txns_step (ram_bus_step base size) reads1 ram ram ->
  bus_txns_step (ram_bus_step base size) reads2 ram ram ->
  reads1 = reads2 /\ result1 = result2.
Proof.
  intro Hleft.
  remember result1 as out1 eqn:Eleft in Hleft.
  revert result1 Eleft reads2 result2.
  induction Hleft as
    [|pa w rest
    |pa w rest
    |pa w rest value txns result Htail IH];
    intros result1 Eleft reads2 result2 Hright Hbus1 Hbus2.
  - inversion Hright; subst. split; reflexivity.
  - inversion Hright; subst. split; reflexivity.
  - inversion Hright; subst.
    + split; reflexivity.
    + destruct (scalar_ram_read_run_head base size pa w RData ram BusFault [] ram Hbus1)
        as (Hreply1 & Htailbus1).
      destruct (scalar_ram_read_run_head base size pa w RData ram (BusOk value) txns ram Hbus2)
        as (Hreply2 & Htailbus2).
      exfalso. congruence.
  - inversion Hright; subst.
    + destruct (scalar_ram_read_run_head base size pa w RData ram (BusOk value) txns ram Hbus1)
        as (Hreply1 & Htailbus1).
      destruct (scalar_ram_read_run_head base size pa w RData ram BusFault [] ram Hbus2)
        as (Hreply2 & Htailbus2).
      exfalso. congruence.
    + destruct (scalar_ram_read_run_head base size pa w RData ram (BusOk value) txns ram Hbus1)
        as (Hreply1 & Htailbus1).
      destruct (scalar_ram_read_run_head base size pa w RData ram (BusOk value0) txns0 ram Hbus2)
        as (Hreply2 & Htailbus2).
      assert (Hvalue : value = value0) by congruence.
      subst value0.
      destruct (IH result eq_refl txns0 result0 H4 Htailbus1 Htailbus2)
        as (Htrace & Hresult).
      subst txns0 result0. split; reflexivity.
Qed.

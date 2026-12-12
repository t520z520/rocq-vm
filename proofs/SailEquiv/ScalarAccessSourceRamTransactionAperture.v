From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace RamChunks StoreBuffer.

Import ListNotations.

(** A successful transaction in a direct-RAM trace cannot have been served by
    the RAM out-of-range constructor.  This recovers the exact request aperture
    needed by the board router, without inspecting the transaction's payload. *)
Definition scalar_source_bus_txn_success (txn : BusTxn) : Prop :=
  exists value, snd txn = BusOk value.

Lemma scalar_source_direct_ram_success_txns_in_aperture base size txns before after :
  Forall scalar_source_bus_txn_success txns ->
  bus_txns_step (ram_bus_step base size) txns before after ->
  Forall (fun txn => req_in_range base size (fst txn) = true) txns.
Proof.
  intros Hsuccess Hstep.
  revert Hsuccess.
  induction Hstep as [state | req response rest state state1 state2 Hhead Htail IH];
    intros Hsuccess.
  - inversion Hsuccess. constructor.
  - inversion Hsuccess as [|txn rest' Hthis Hrest]; subst txn rest'.
    destruct Hthis as [value Hresponse]. cbn in Hresponse. subst response.
    inversion Hhead; subst; try solve [constructor; [simpl; assumption|eapply IH; eassumption]].
    all: try discriminate.
Qed.

(** The project-wide successful-walk predicate is stronger than the success
    predicate above, so it can feed the aperture lemma directly. *)
Lemma scalar_source_ram_walk_success_txns_in_aperture base size walk before after :
  Forall scalar_ram_load_store_success walk ->
  bus_txns_step (ram_bus_step base size) walk before after ->
  Forall (fun txn => req_in_range base size (fst txn) = true) walk.
Proof.
  intros Hsuccess Hstep.
  eapply scalar_source_direct_ram_success_txns_in_aperture; [|exact Hstep].
  eapply Forall_impl; [|exact Hsuccess].
  intros [req response] [Hnoamo [value Hresponse]].
  cbn in *. now exists value.
Qed.

(** A successful Sv39 translation supplies the success half for every PTE
    transaction.  Pairing it with its witnessed RAM walk therefore yields an
    aperture certificate for every page-walk request. *)
Lemma scalar_source_successful_translation_walk_in_aperture
    cfg cs tlb priv access va walk pa tlb' base size ram ram' :
  translate_addr_direct cfg cs tlb priv access va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) walk ram ram' ->
  Forall (fun txn => req_in_range base size (fst txn) = true) walk.
Proof.
  intros Htranslation Hwalk.
  eapply scalar_source_ram_walk_success_txns_in_aperture; [|exact Hwalk].
  eapply scalar_direct_success_translation_load_store_trace; eassumption.
Qed.

(** The same projection applies to a witnessed walk followed by a canonical
    one- or two-fragment data execution and the hart's buffered drain.  The
    caller supplies the concrete bus execution and the per-segment success
    facts; the result is in the shape expected by exact-board RAM routing. *)
Lemma scalar_source_direct_ram_success_segments_in_aperture
    base size walk data drain before after :
  Forall scalar_source_bus_txn_success walk ->
  Forall scalar_source_bus_txn_success data ->
  Forall scalar_source_bus_txn_success drain ->
  bus_txns_step (ram_bus_step base size) (walk ++ data ++ drain) before after ->
  Forall (fun txn => req_in_range base size (fst txn) = true)
    (walk ++ data ++ drain).
Proof.
  intros Hwalk Hdata Hdrain Hbus.
  eapply scalar_source_direct_ram_success_txns_in_aperture; [|exact Hbus].
  repeat rewrite Forall_app. repeat split; assumption.
Qed.

(** Drains are successful by construction.  Their request addresses are not
    assumed in range; the witnessed direct-RAM run forces that fact. *)
Lemma scalar_source_buffer_drain_success entries :
  Forall scalar_source_bus_txn_success (map drain_txn entries).
Proof.
  induction entries as [|entry rest IH]; [constructor|].
  cbn [map]. constructor; [now exists (Z_to_bv 64 0)|exact IH].
Qed.

Lemma scalar_source_successful_translation_walk_and_drain_aperture
    cfg cs tlb priv access va walk pa tlb' buffer base size before after :
  translate_addr_direct cfg cs tlb priv access va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) (walk ++ map drain_txn buffer) before after ->
  Forall (fun txn => req_in_range base size (fst txn) = true)
    (walk ++ map drain_txn buffer).
Proof.
  intros Htranslation Hbus.
  eapply scalar_source_direct_ram_success_txns_in_aperture; [|exact Hbus].
  rewrite Forall_app. split.
  - eapply Forall_impl; [|eapply scalar_direct_success_translation_load_store_trace; exact Htranslation].
    intros [req response] [Hnoamo [value Hresponse]]. cbn in *. now exists value.
  - apply scalar_source_buffer_drain_success.
Qed.

(** Source split stores commit the first fragment before the second walk.  This
    lemma gets the router aperture for that whole source trace using only the
    two successful translation witnesses and the actual RAM execution. *)
Lemma scalar_source_successful_split_store_trace_aperture
    cfg cs tlb0 tlb1 tlb2 priv va0 va1 walk0 walk1 pa0 pa1
    entries0 entries1 base size before after :
  translate_addr_direct cfg cs tlb0 priv AccStore va0 walk0 (TransOk pa0 tlb1) ->
  translate_addr_direct cfg cs tlb1 priv AccStore va1 walk1 (TransOk pa1 tlb2) ->
  bus_txns_step (ram_bus_step base size)
    (walk0 ++ map drain_txn entries0 ++ walk1 ++ map drain_txn entries1)
    before after ->
  Forall (fun txn => req_in_range base size (fst txn) = true)
    (walk0 ++ map drain_txn entries0 ++ walk1 ++ map drain_txn entries1).
Proof.
  intros Htrans0 Htrans1 Hbus.
  eapply scalar_source_direct_ram_success_txns_in_aperture; [|exact Hbus].
  repeat rewrite Forall_app. repeat split.
  - eapply Forall_impl; [|eapply scalar_direct_success_translation_load_store_trace; exact Htrans0].
    intros [req response] [Hnoamo [value Hresponse]]. cbn in *. now exists value.
  - apply scalar_source_buffer_drain_success.
  - eapply Forall_impl; [|eapply scalar_direct_success_translation_load_store_trace; exact Htrans1].
    intros [req response] [Hnoamo [value Hresponse]]. cbn in *. now exists value.
  - apply scalar_source_buffer_drain_success.
Qed.

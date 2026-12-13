(** * Classify an actual routed source step from its canonical fetch *)
From Stdlib Require Import List ZArith Program.Equality.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary
  ScalarAccessSourceFetchObservationDeterminism.

Import ListNotations.

Local Lemma scalar_source_classifier_bus_prefix {S} (bus : BusSlaveRel S) xs ys s0 s2 :
  bus_txns_step bus (xs ++ ys) s0 s2 ->
  exists s1, bus_txns_step bus xs s0 s1 /\ bus_txns_step bus ys s1 s2.
Proof.
  revert s0. induction xs as [|[req resp] xs IH]; intros s0 Hbus.
  - exists s0. split; [constructor|exact Hbus].
  - cbn [app] in Hbus. inversion Hbus; subst.
    match goal with
    | Htail : bus_txns_step bus (xs ++ ys) ?mid ?last |- _ =>
        destruct (IH mid Htail) as (middle & Hprefix & Hsuffix);
        exists middle; split; [econstructor; eassumption|exact Hsuffix]
    end.
Qed.

Ltac scalar_source_classify_by_fetch cfg h base size ram canonical_txns canonical_result
    Hreflect Hcoherent Hrange Hcanonical Hcanonical_bus :=
  let Hobs := fresh "Hobs" in
  let Hsuffix_route := fresh "Hsuffix_route" in
  match goal with
  | Hfetch : fetch_instr_using translate_addr_direct ?cfg0 ?h0 ?fetch_txns ?observed,
    Hbus_event : bus_txns_step ?route0 ?event_txns0 ?start0 ?finish0 |- _ =>
      let Hfetch_route := fresh "Hfetch_route" in
      first [assert (Hfetch_route : bus_txns_step route0 fetch_txns start0 finish0)
               by exact Hbus_event
            | lazymatch event_txns0 with
              | fetch_txns ++ ?suffix =>
                  destruct (scalar_source_classifier_bus_prefix route0 fetch_txns suffix
                    start0 finish0 Hbus_event)
                    as (middle & Hfetch_route & Hsuffix_route)
              end];
      let Hfetch_ram := fresh "Hfetch_ram" in
      let Hfetch_finish := fresh "Hfetch_finish" in
      destruct (Hreflect fetch_txns observed _ Hfetch Hfetch_route)
        as [Hfetch_ram Hfetch_finish];
      try rewrite Hfetch_finish in Hsuffix_route;
      pose proof (scalar_source_coherent_fetch_observation_deterministic
        cfg h base size ram fetch_txns canonical_txns observed
        canonical_result
        ram ram Hrange Hcoherent Hfetch Hcanonical Hfetch_ram Hcanonical_bus)
        as Hobs;
      cbn [scalar_source_fetch_observation] in Hobs
  end;
  inversion Hobs; subst; try discriminate; try congruence;
  try solve [match goal with
    | Hcase : _ \/ _ |- _ =>
        let rec crush candidate :=
          lazymatch type of candidate with
          | _ \/ _ => destruct candidate as [candidate|candidate]; crush candidate
          | exists _, _ => destruct candidate as [? candidate]; crush candidate
          | _ /\ _ => destruct candidate as [candidate _];
              first [discriminate candidate|congruence]
          | _ => first [discriminate candidate|congruence]
          end in crush Hcase
    end].

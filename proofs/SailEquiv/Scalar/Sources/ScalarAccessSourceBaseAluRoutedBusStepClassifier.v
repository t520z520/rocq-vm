From Stdlib Require Import List ZArith Program.Equality.
From RocqVM.Base Require Import Platform Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39.
From RocqVMProofs.SailEquiv Require Import DecodedBaseALU ICacheBoundary
  ScalarAccessSourceFetchReadPrefix ScalarAccessSourceFetchObservationDeterminism
  ScalarAccessSourceRetiredStepFetchPrefix.

Import ListNotations.

Local Lemma scalar_bus_txns_prefix {S} (bus : BusSlaveRel S) xs ys s0 s2 :
  bus_txns_step bus (xs ++ ys) s0 s2 ->
  exists s1, bus_txns_step bus xs s0 s1 /\ bus_txns_step bus ys s1 s2.
Proof.
  revert s0. induction xs as [|[req resp] xs IH]; intros s0 Hbus.
  - exists s0. split; [constructor|exact Hbus].
  - cbn [app] in Hbus. inversion Hbus; subst.
    edestruct IH as (s1 & Hprefix & Hsuffix); [eassumption|].
    exists s1. split; [econstructor; eassumption|exact Hsuffix].
Qed.

(** Classify any bus boundary action from a canonical successful
    BaseALU fetch.  The actual served fetch may use a different cache path,
    so this deliberately returns its own fetch transaction list rather than
    asserting equality with [canonical_txns]. *)
Theorem scalar_source_basealu_routed_bus_step_classified
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (base size : Z) (h : HartState) (ram : RamState)
    {S : Type} (route : BusSlaveRel S) (start finish : S)
    (canonical_txns event_txns : list BusTxn) (raw : word32)
    (c : BaseALU) (rd : reg_id) (tlb : TlbState) (ic : ICacheState)
    (outcome : HartOutcome) (boundary : HartState) :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains base size pa W2 = true) ->
  (forall txns result s1,
    fetch_instr_direct cfg h txns result ->
    bus_txns_step route txns start s1 ->
    bus_txns_step (ram_bus_step base size) txns ram ram /\ s1 = start) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  hart_sbuf h = [] ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb ic) ->
  bus_txns_step (ram_bus_step base size) canonical_txns ram ram ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (outcome, HBus event_txns) boundary ->
  bus_txns_step route event_txns start finish ->
  exists fetch_txns actual_tlb actual_ic,
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 4 raw (Some (vm_base_alu c rd)) actual_tlb actual_ic) /\
    bus_txns_step (ram_bus_step base size) fetch_txns ram ram /\
    finish = start /\
    outcome = HRetired /\
    event_txns = fetch_txns /\
    boundary = retire_base_alu h c rd actual_tlb actual_ic 4.
Proof.
  intros Hrange Hreflect Hcoherent Hempty Hcanonical Hcanonical_bus Hstep Hbus_event.
  dependent destruction Hstep; try congruence.
  all: match goal with
  | Hfetch : fetch_instr_using translate_addr_direct ?cfg ?h ?txns ?observed,
    Hbus_event : bus_txns_step _ ?event _ _ |- _ =>
      lazymatch observed with
      | FetchOk _ _ (Some (vm_base_alu _ _)) _ _ => fail
      | _ =>
        let Hfetch_route := fresh "Hfetch_route" in
        first [assert (Hfetch_route : bus_txns_step route txns start finish)
                 by exact Hbus_event
              | lazymatch event with
                | txns ++ ?suffix =>
                  let middle := fresh "middle" in
                  destruct (scalar_bus_txns_prefix route txns suffix start finish Hbus_event)
                    as [middle [Hfetch_route _]]
                end];
        let Hfetch_bus := fresh "Hfetch_bus" in
        destruct (Hreflect txns observed _ Hfetch Hfetch_route) as [Hfetch_bus _];
        pose proof (scalar_source_coherent_fetch_observation_deterministic
          cfg h base size ram txns canonical_txns observed _
          ram ram Hrange Hcoherent Hfetch Hcanonical Hfetch_bus Hcanonical_bus)
          as Hobs;
        cbn [scalar_source_fetch_observation] in Hobs;
        destruct c; cbn [vm_base_alu] in Hobs; try discriminate
      end
  end.
  all: cbn [vm_base_alu] in *; inversion Hobs; subst; try discriminate; try congruence.
  all: try solve [match goal with
    | Hfp : is_fp_instr _ = true |- _ => discriminate Hfp
    | Hfp : fp_dst_freg _ <> None \/ fp_dst_xreg _ <> None |- _ =>
        destruct Hfp as [Hfp | Hfp]; exfalso; apply Hfp; reflexivity
    end].
  all: try solve [match goal with
    | Heq : (if ?b then _ else _) = _ |- _ => destruct b; discriminate Heq
    end].
  all: match goal with
  | Hcase : _ \/ _ |- _ =>
    let rec classify candidate :=
      lazymatch type of candidate with
      | _ \/ _ => destruct candidate as [candidate|candidate]; classify candidate
      | exists _, _ => destruct candidate as [? candidate]; classify candidate
      | _ /\ _ =>
        let Hins := fresh "Hins" in
        destruct candidate as [Hins candidate];
        first [discriminate Hins
              |inversion Hins; subst;
               match goal with
               | Hfetch : fetch_instr_using translate_addr_direct _ _ ?txns ?res,
                 Hbus_event : bus_txns_step _ ?txns _ ?finish |- _ =>
                   destruct (Hreflect txns res finish Hfetch Hbus_event)
                     as (Hdirect & Hfinish);
                   exists txns; do 2 eexists;
                   split; [exact Hfetch|];
                   split; [exact Hdirect|]; split; [exact Hfinish|];
                   repeat split; reflexivity
               end]
      end in
    classify Hcase
  end.
Qed.

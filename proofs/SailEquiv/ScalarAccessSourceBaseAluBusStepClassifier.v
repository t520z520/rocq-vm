From Stdlib Require Import List ZArith Program.Equality.
From RocqVM.Base Require Import Platform Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39.
From RocqVMProofs.SailEquiv Require Import DecodedBaseALU ICacheBoundary
  ScalarAccessSourceFetchReadPrefix ScalarAccessSourceFetchObservationDeterminism
  ScalarAccessSourceRetiredStepFetchPrefix.

Import ListNotations.

(** Classify any bus boundary action from a canonical successful
    BaseALU fetch.  The actual served fetch may use a different cache path,
    so this deliberately returns its own fetch transaction list rather than
    asserting equality with [canonical_txns]. *)
Theorem scalar_source_basealu_bus_step_classified
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (base size : Z) (h : HartState) (ram middle : RamState)
    (canonical_txns event_txns : list BusTxn) (raw : word32)
    (c : BaseALU) (rd : reg_id) (tlb : TlbState) (ic : ICacheState)
    (outcome : HartOutcome) (boundary : HartState) :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains base size pa W2 = true) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  hart_sbuf h = [] ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb ic) ->
  bus_txns_step (ram_bus_step base size) canonical_txns ram ram ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (outcome, HBus event_txns) boundary ->
  bus_txns_step (ram_bus_step base size) event_txns ram middle ->
  exists fetch_txns actual_tlb actual_ic,
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 4 raw (Some (vm_base_alu c rd)) actual_tlb actual_ic) /\
    outcome = HRetired /\
    event_txns = fetch_txns /\
    boundary = retire_base_alu h c rd actual_tlb actual_ic 4.
Proof.
  intros Hrange Hcoherent Hempty Hcanonical Hcanonical_bus Hstep Hbus_event.
  dependent destruction Hstep; try congruence.
  all: match goal with
  | Hfetch : fetch_instr_using translate_addr_direct ?cfg ?h ?txns ?observed,
    Hbus_event : bus_txns_step _ ?event _ _ |- _ =>
      lazymatch observed with
      | FetchOk _ _ (Some (vm_base_alu _ _)) _ _ => fail
      | _ =>
        let Hfetch_bus := fresh "Hfetch_bus" in
        first [assert (Hfetch_bus : bus_txns_step (ram_bus_step base size) txns ram middle)
                 by exact Hbus_event
              | lazymatch event with
                | txns ++ ?suffix =>
                  let Hloads := fresh "Hloads" in
                  assert (Hloads : Forall ram_load_transaction txns)
                    by exact (ScalarAccessSourceRetiredStepFetchPrefix.scalar_retired_step_fetch_only_loads
                                cfg h txns observed Hfetch);
                  destruct (scalar_ram_read_prefix base size txns suffix ram middle
                    Hloads Hbus_event) as [Hfetch_bus _]
                end];
        pose proof (scalar_source_coherent_fetch_observation_deterministic
          cfg h base size ram txns canonical_txns observed _
          _ ram Hrange Hcoherent Hfetch Hcanonical Hfetch_bus Hcanonical_bus)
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
               do 3 eexists; split; [eassumption|repeat split; reflexivity]]
      end in
    classify Hcase
  end.
Qed.

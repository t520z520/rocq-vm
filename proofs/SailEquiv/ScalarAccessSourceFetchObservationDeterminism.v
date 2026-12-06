(** * Coherent source fetches agree on instructions and faults *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart Decode.
From RocqVMProofs.SailEquiv Require Import BareFetch ICacheBoundary
  ScalarAccessSourceTranslationDeterminism ScalarAccessSourceFetchReadPrefix.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_source_half_observation (res : HalfFetchRes) :
    (word16 * TlbState) + (Exception * vaddr * TlbState) :=
  match res with
  | HalfOk lo tlb _ => inl (lo, tlb)
  | HalfFault exc va tlb => inr (exc, va, tlb)
  end.

Definition scalar_source_fetch_observation (res : FetchResult) :
    (Z * word32 * option Instr * TlbState) + (Exception * vaddr * TlbState) :=
  match res with
  | FetchOk len raw decoded tlb _ => inl (len, raw, decoded, tlb)
  | FetchFault exc va tlb => inr (exc, va, tlb)
  end.

Local Definition scalar_half_cache_coherent ram res : Prop :=
  match res with
  | HalfOk _ _ ic => icache_byte_matches_ram ram ic
  | HalfFault _ _ _ => True
  end.

Local Definition scalar_observe_half_after_translation cfg cs tlb priv va ram translated :
    (word16 * TlbState) + (Exception * vaddr * TlbState) :=
  match translated with
  | TransFault exc => inr (exc, va, tlb)
  | TransOk pa tlb' =>
      if pmp_check (csr_pmp cs) priv pa W2 AccFetch then
        match pma_check_access cfg pa W2 AccFetch false false with
        | Some _ => inl (ram_half ram pa, tlb')
        | None => inr (ExcInstrAccessFault, va, tlb')
        end
      else inr (ExcInstrAccessFault, va, tlb')
  end.

(** An allowed fetch is served in RAM. A coherent cache hit may omit that
    data transaction but agrees with the bytes of a bus-backed fetch. *)
Local Lemma scalar_source_half_observation_from_ram cfg cs tlb ic priv va base size ram
    txns res suffix final :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains base size pa W2 = true) ->
  icache_byte_matches_ram ram ic ->
  fetch_half_using translate_addr_direct cfg cs tlb ic priv va txns res ->
  bus_txns_step (ram_bus_step base size) (txns ++ suffix) ram final ->
  exists walk translated,
    translate_addr_direct cfg cs tlb priv AccFetch va walk translated /\
    bus_txns_step (ram_bus_step base size) walk ram ram /\
    scalar_source_half_observation res =
      scalar_observe_half_after_translation cfg cs tlb priv va ram translated /\
    scalar_half_cache_coherent ram res /\
    bus_txns_step (ram_bus_step base size) suffix ram final.
Proof.
  intros Hrange Hcache Hfetch Hbus.
  destruct Hfetch as [walk exc Htrans | walk pa tlb' Htrans Hdenied
    | walk pa tlb' lo Htrans Hpmp Hpma Hhit | walk pa tlb' data Htrans Hpmp Hpma
    | walk pa tlb' Htrans Hpmp Hpma].
  - destruct (ScalarAccessSourceFetchReadPrefix.scalar_ram_read_prefix base size walk suffix ram final
      (ScalarAccessSourceFetchReadPrefix.scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans)
      Hbus) as [Hwalk Hsuffix].
    exists walk, (TransFault exc). repeat split; assumption.
  - destruct (ScalarAccessSourceFetchReadPrefix.scalar_ram_read_prefix base size walk suffix ram final
      (ScalarAccessSourceFetchReadPrefix.scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans)
      Hbus) as [Hwalk Hsuffix].
    exists walk, (TransOk pa tlb'). split; [exact Htrans|]. split; [exact Hwalk|].
    split; [|exact (conj I Hsuffix)].
    cbn [scalar_source_half_observation scalar_observe_half_after_translation].
    destruct Hdenied as [Hpmp|Hpma].
    + now rewrite Hpmp.
    + rewrite Hpma. destruct (pmp_check (csr_pmp cs) priv pa W2 AccFetch); reflexivity.
  - destruct (ScalarAccessSourceFetchReadPrefix.scalar_ram_read_prefix base size walk suffix ram final
      (ScalarAccessSourceFetchReadPrefix.scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans)
      Hbus) as [Hwalk Hsuffix].
    pose proof (icache_byte_matches_ram_implies_half _ _ Hcache _ _ Hhit) as Hlo.
    exists walk, (TransOk pa tlb'). split; [exact Htrans|]. split; [exact Hwalk|].
    split; [|exact (conj Hcache Hsuffix)].
    cbn [scalar_source_half_observation scalar_observe_half_after_translation].
    rewrite Hpmp, Hlo. destruct (pma_check_access cfg pa W2 AccFetch false false);
      [reflexivity|contradiction].
  - rewrite <- app_assoc in Hbus. cbn [app] in Hbus.
    destruct (ScalarAccessSourceFetchReadPrefix.scalar_ram_read_prefix base size walk _ ram final
      (ScalarAccessSourceFetchReadPrefix.scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans)
      Hbus) as [Hwalk Hrest].
    destruct (scalar_ram_load_trace_head base size pa W2 RFetch ram (BusOk data) suffix final
      Hrest) as (Hreply & Hsuffix).
    rewrite (Hrange pa Hpma) in Hreply. injection Hreply as ->.
    exists walk, (TransOk pa tlb'). split; [exact Htrans|]. split; [exact Hwalk|].
    split.
    + cbn [scalar_source_half_observation scalar_observe_half_after_translation].
      rewrite Hpmp. destruct (pma_check_access cfg pa W2 AccFetch false false);
        [reflexivity|contradiction].
    + split; [exact (icache_insert_ram_half_preserves_bytes ram ic pa Hcache)|exact Hsuffix].
  - rewrite <- app_assoc in Hbus. cbn [app] in Hbus.
    destruct (ScalarAccessSourceFetchReadPrefix.scalar_ram_read_prefix base size walk _ ram final
      (ScalarAccessSourceFetchReadPrefix.scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans)
      Hbus) as [_ Hrest].
    destruct (scalar_ram_load_trace_head base size pa W2 RFetch ram BusFault suffix final
      Hrest) as (Hreply & _).
    rewrite (Hrange pa Hpma) in Hreply. discriminate.
Qed.

Lemma scalar_source_coherent_half_observation_deterministic
    cfg cs tlb priv va base size ram ic1 ic2 txns1 txns2 res1 res2 suffix1 suffix2 final1 final2 :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains base size pa W2 = true) ->
  icache_byte_matches_ram ram ic1 ->
  icache_byte_matches_ram ram ic2 ->
  fetch_half_using translate_addr_direct cfg cs tlb ic1 priv va txns1 res1 ->
  fetch_half_using translate_addr_direct cfg cs tlb ic2 priv va txns2 res2 ->
  bus_txns_step (ram_bus_step base size) (txns1 ++ suffix1) ram final1 ->
  bus_txns_step (ram_bus_step base size) (txns2 ++ suffix2) ram final2 ->
  scalar_source_half_observation res1 = scalar_source_half_observation res2 /\
  scalar_half_cache_coherent ram res1 /\ scalar_half_cache_coherent ram res2 /\
  bus_txns_step (ram_bus_step base size) suffix1 ram final1 /\
  bus_txns_step (ram_bus_step base size) suffix2 ram final2.
Proof.
  intros Hrange Hcache1 Hcache2 Hfetch1 Hfetch2 Hbus1 Hbus2.
  destruct (scalar_source_half_observation_from_ram cfg cs tlb ic1 priv va base size ram
    txns1 res1 suffix1 final1 Hrange Hcache1 Hfetch1 Hbus1)
    as (walk1 & out1 & Hwalk1 & Hram1 & Hobs1 & Hcoh1 & Htail1).
  destruct (scalar_source_half_observation_from_ram cfg cs tlb ic2 priv va base size ram
    txns2 res2 suffix2 final2 Hrange Hcache2 Hfetch2 Hbus2)
    as (walk2 & out2 & Hwalk2 & Hram2 & Hobs2 & Hcoh2 & Htail2).
  destruct (scalar_source_direct_translation_ram_deterministic base size ram cfg cs tlb priv
    AccFetch va walk1 out1 walk2 out2 Hwalk1 Hwalk2 Hram1 Hram2) as [_ Heq].
  split; [now rewrite Hobs1, Hobs2, Heq|].
  exact (conj Hcoh1 (conj Hcoh2 (conj Htail1 Htail2))).
Qed.

Local Lemma scalar_source_half_fetch_only_loads cfg cs tlb ic priv va txns res :
  fetch_half_using translate_addr_direct cfg cs tlb ic priv va txns res ->
  Forall ScalarAccessSourceFetchReadPrefix.ram_load_transaction txns.
Proof.
  destruct 1;
    try solve [eapply ScalarAccessSourceFetchReadPrefix.scalar_source_translation_only_loads;
      eassumption];
    apply Forall_app; split.
  all: first [eapply ScalarAccessSourceFetchReadPrefix.scalar_source_translation_only_loads; eassumption
    |apply Forall_cons; [exact I|apply Forall_nil]
    |apply Forall_nil].
Qed.

(** A source instruction fetch preserves the RAM byte map even when the
    low or high half faults. This needs no cache-coherence assumption. *)
Theorem scalar_source_fetch_ram_preserved cfg h base size txns res ram final :
  fetch_instr_direct cfg h txns res ->
  bus_txns_step (ram_bus_step base size) txns ram final ->
  final = ram.
Proof.
  intros Hfetch Hbus.
  assert (Hloads : Forall ScalarAccessSourceFetchReadPrefix.ram_load_transaction txns).
  { destruct Hfetch; try solve [constructor];
      try solve [eapply scalar_source_half_fetch_only_loads; eassumption];
      apply Forall_app; split; eapply scalar_source_half_fetch_only_loads; eassumption. }
  rewrite <- (app_nil_r txns) in Hbus.
  destruct (ScalarAccessSourceFetchReadPrefix.scalar_ram_read_prefix base size txns [] ram final
    Hloads Hbus) as [_ Hend].
  inversion Hend. reflexivity.
Qed.

Local Ltac normalize_source_fetch_bus Hbus prefix :=
  lazymatch type of Hbus with
  | bus_txns_step _ (prefix ++ _) _ _ => idtac
  | bus_txns_step _ prefix _ _ => rewrite <- (app_nil_r prefix) in Hbus
  end.

Local Ltac compare_source_fetch_halves Hfetch1 Hfetch2 Hbus1 Hbus2 Hrange Hcache1 Hcache2 :=
  lazymatch type of Hfetch1 with
  | fetch_half_using translate_addr_direct ?cfg ?cs ?tlb ?ic1 ?priv ?va ?txns1 ?res1 =>
    lazymatch type of Hfetch2 with
    | fetch_half_using translate_addr_direct _ _ _ ?ic2 _ _ ?txns2 ?res2 =>
      normalize_source_fetch_bus Hbus1 txns1;
      normalize_source_fetch_bus Hbus2 txns2;
      lazymatch type of Hbus1 with
      | bus_txns_step (ram_bus_step ?base ?size) (txns1 ++ ?suffix1) ?ram ?final1 =>
        lazymatch type of Hbus2 with
        | bus_txns_step _ (txns2 ++ ?suffix2) _ ?final2 =>
          let Hobs := fresh "Hobs" in
          let Hcoh1 := fresh "Hcoherent" in
          let Hcoh2 := fresh "Hcoherent" in
          let Htail1 := fresh "Htail" in
          let Htail2 := fresh "Htail" in
          destruct (scalar_source_coherent_half_observation_deterministic
            cfg cs tlb priv va base size ram ic1 ic2 txns1 txns2 res1 res2 suffix1 suffix2 final1 final2
            Hrange Hcache1 Hcache2 Hfetch1 Hfetch2 Hbus1 Hbus2)
            as (Hobs & Hcoh1 & Hcoh2 & Htail1 & Htail2);
          cbn [scalar_source_half_observation scalar_half_cache_coherent] in Hobs, Hcoh1, Hcoh2;
          inversion Hobs; subst
        end
      end
    end
  end.

(** The two runs may choose different cache behavior.  Successful runs agree
    on length, raw bytes, decode and final TLB. Failed runs agree on the
    exception, faulting virtual address and final TLB. *)
Theorem scalar_source_coherent_fetch_observation_deterministic
    cfg h base size ram txns1 txns2 res1 res2 final1 final2 :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains base size pa W2 = true) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct cfg h txns1 res1 ->
  fetch_instr_direct cfg h txns2 res2 ->
  bus_txns_step (ram_bus_step base size) txns1 ram final1 ->
  bus_txns_step (ram_bus_step base size) txns2 ram final2 ->
  scalar_source_fetch_observation res1 = scalar_source_fetch_observation res2.
Proof.
  intros Hrange Hcoherent Hfetch1 Hfetch2 Hbus1 Hbus2.
  destruct Hfetch1; destruct Hfetch2; try congruence.
  all: match goal with
    | F1 : fetch_half_using _ _ _ _ _ _ (hart_pc ?source_h) _ _,
      F2 : fetch_half_using _ _ _ _ _ _ (hart_pc ?source_h) _ _ |- _ =>
        first [compare_source_fetch_halves F1 F2 Hbus1 Hbus2 Hrange Hcoherent Hcoherent
              |compare_source_fetch_halves F2 F1 Hbus1 Hbus2 Hrange Hcoherent Hcoherent];
        try reflexivity; try congruence
    end.
  all: match goal with
    | F1 : fetch_half_using _ _ _ _ ?ic1 _ (bv_add_Z (hart_pc ?source_h) 2) ?t1 _,
      F2 : fetch_half_using _ _ _ _ ?ic2 _ (bv_add_Z (hart_pc ?source_h) 2) ?t2 _,
      C1 : icache_byte_matches_ram ?memory ?ic1, C2 : icache_byte_matches_ram ?memory ?ic2,
      B1 : bus_txns_step (ram_bus_step ?start ?extent) ?t1 ?memory _,
      B2 : bus_txns_step (ram_bus_step ?start ?extent) ?t2 ?memory _ |- _ =>
        compare_source_fetch_halves F1 F2 B1 B2 Hrange C1 C2;
        reflexivity
    end.
Qed.

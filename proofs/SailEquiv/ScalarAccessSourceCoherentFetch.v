(** * Reflect any routed source half-fetch against coherent RAM bytes *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart Decode.
From RocqVMProofs.SailEquiv Require Import BareFetch ICacheBoundary
  ScalarAccessSourceTranslationDeterminism ScalarAccessSourceFetchReadPrefix.

Import ListNotations.
Open Scope Z_scope.

(** The actual source may fetch from the I-cache or issue the RAM read.
    Either route returns the same halfword and a coherent cache. *)
Theorem scalar_source_coherent_half_from_translation cfg cs tlb priv va ic base size ram
    pa tlb' walk txns result suffix final :
  (forall translation observed,
    translate_addr_direct cfg cs tlb priv AccFetch va translation observed ->
    bus_txns_step (ram_bus_step base size) translation ram ram ->
    translation = walk /\ observed = TransOk pa tlb') ->
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
  pma_check_access cfg pa W2 AccFetch false false <> None ->
  range_contains base size pa W2 = true ->
  icache_byte_matches_ram ram ic ->
  fetch_half_using translate_addr_direct cfg cs tlb ic priv va txns result ->
  bus_txns_step (ram_bus_step base size) (txns ++ suffix) ram final ->
  exists ic',
    result = HalfOk (ram_half ram pa) tlb' ic' /\
    icache_byte_matches_ram ram ic' /\
    bus_txns_step (ram_bus_step base size) suffix ram final.
Proof.
  intros Htranslation Hpmp Hpma Hrange Hcoherent Hfetch Hbus.
  destruct Hfetch as [ts exc Htrans | ts address tlb1 Htrans Hdenied
    | ts address tlb1 half Htrans Hperm Hallowed Hhit
    | ts address tlb1 data Htrans Hperm Hallowed
    | ts address tlb1 Htrans Hperm Hallowed].
  - destruct (scalar_ram_read_prefix base size ts suffix ram final
      (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans) Hbus) as [Hwalk _].
    destruct (Htranslation _ _ Htrans Hwalk) as [_ Hout]. discriminate.
  - destruct (scalar_ram_read_prefix base size ts suffix ram final
      (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans) Hbus) as [Hwalk _].
    destruct (Htranslation _ _ Htrans Hwalk) as [_ Hout]. injection Hout as -> ->.
    destruct Hdenied; contradiction || congruence.
  - destruct (scalar_ram_read_prefix base size ts suffix ram final
      (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans) Hbus) as [Hwalk Hrest].
    destruct (Htranslation _ _ Htrans Hwalk) as [_ Hout]. injection Hout as -> ->.
    pose proof (icache_byte_matches_ram_implies_half _ _ Hcoherent _ _ Hhit) as Hhalf.
    subst half. exists ic. exact (conj eq_refl (conj Hcoherent Hrest)).
  - rewrite <- app_assoc in Hbus. cbn in Hbus.
    destruct (scalar_ram_read_prefix base size ts _ ram final
      (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans) Hbus) as [Hwalk Hrest].
    destruct (Htranslation _ _ Htrans Hwalk) as [_ Hout]. injection Hout as -> ->.
    inversion Hrest; subst.
    match goal with
    | Hread : ram_bus_step _ _ (BusLoad _ W2 RFetch) _ (BusOk _) _ |- _ =>
      inversion Hread; subst; try congruence
    end.
    eexists. split; [reflexivity|]. split.
    + now apply icache_insert_ram_half_preserves_bytes.
    + assumption.
  - rewrite <- app_assoc in Hbus. cbn in Hbus.
    destruct (scalar_ram_read_prefix base size ts _ ram final
      (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans) Hbus) as [Hwalk Hrest].
    destruct (Htranslation _ _ Htrans Hwalk) as [_ Hout]. injection Hout as -> ->.
    inversion Hrest; subst.
    match goal with
    | Hread : ram_bus_step _ _ (BusLoad _ W2 RFetch) _ BusFault _ |- _ =>
      inversion Hread; subst; simpl in *; congruence
    end.
Qed.

(** The caller can choose a bus-backed fetch. Any other routed fetch from a
    coherent cache sees the same instruction bytes and final direct TLB. *)
Theorem scalar_source_coherent_fetch_from_translation cfg h base size ram
    low_pa low_tlb low_walk high_pa high_tlb high_walk txns result ram' :
  let pc := hart_pc h in
  let upper := bv_add_Z pc 2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let lo := ram_half ram low_pa in
  let raw := bv_concat 32 (ram_half ram high_pa) lo in
  bv_bit pc 0 = false ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc low_walk (TransOk low_pa low_tlb) ->
  bus_txns_step (ram_bus_step base size) low_walk ram ram ->
  fetch_permission cfg cs priv low_pa ->
  range_contains base size low_pa W2 = true ->
  (is_compressed lo = false ->
    translate_addr_direct cfg cs low_tlb priv AccFetch upper high_walk (TransOk high_pa high_tlb) /\
    bus_txns_step (ram_bus_step base size) high_walk ram ram /\
    fetch_permission cfg cs priv high_pa /\ range_contains base size high_pa W2 = true) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct cfg h txns result ->
  bus_txns_step (ram_bus_step base size) txns ram ram' ->
  exists ic',
    result = (if is_compressed lo then FetchOk 2 (zext32 lo) (decode16 lo) low_tlb ic'
      else FetchOk 4 raw (decode32 raw) high_tlb ic') /\
    icache_byte_matches_ram ram ic' /\ ram' = ram.
Proof.
  intros pc upper cs priv lo raw Halign Hlow Hlow_bus [Hlow_pmp Hlow_pma] Hlow_range Hhigh
    Hcoherent Hfetch Hbus.
  assert (Hlo : forall txns res rest,
    fetch_half_using translate_addr_direct cfg cs (hart_tlb h) (hart_icache h) priv pc txns res ->
    bus_txns_step (ram_bus_step base size) (txns ++ rest) ram ram' ->
    exists ic', res = HalfOk lo low_tlb ic' /\
      icache_byte_matches_ram ram ic' /\ bus_txns_step (ram_bus_step base size) rest ram ram').
  { intros tt out rest Hf Hb.
    eapply scalar_source_coherent_half_from_translation; try eassumption.
    intros observed result' Htrans Hbus_observed.
    exact (scalar_source_direct_translation_ram_deterministic base size ram cfg cs (hart_tlb h)
      priv AccFetch pc observed result' low_walk (TransOk low_pa low_tlb)
      Htrans Hlow Hbus_observed Hlow_bus). }
  assert (Hhi : forall ic txns res,
    is_compressed lo = false ->
    icache_byte_matches_ram ram ic ->
    fetch_half_using translate_addr_direct cfg cs low_tlb ic priv upper txns res ->
    bus_txns_step (ram_bus_step base size) txns ram ram' ->
    exists ic', res = HalfOk (ram_half ram high_pa) high_tlb ic' /\
      icache_byte_matches_ram ram ic' /\ ram' = ram).
  { intros ic tt out Hbase Hcache Hf Hb.
    destruct (Hhigh Hbase) as (Htrans & Hwalk & [Hpmp Hpma] & Hrange).
    rewrite <- (app_nil_r tt) in Hb.
    assert (Hmatch : forall observed r,
      translate_addr_direct cfg cs low_tlb priv AccFetch upper observed r ->
      bus_txns_step (ram_bus_step base size) observed ram ram ->
      observed = high_walk /\ r = TransOk high_pa high_tlb).
    { intros observed r Hobs Hbus_obs. exact (scalar_source_direct_translation_ram_deterministic
        base size ram cfg cs low_tlb priv AccFetch upper observed r high_walk (TransOk high_pa high_tlb)
        Hobs Htrans Hbus_obs Hwalk). }
    destruct (scalar_source_coherent_half_from_translation cfg cs low_tlb priv upper ic
      base size ram high_pa high_tlb high_walk tt out [] ram'
      Hmatch Hpmp Hpma Hrange Hcache Hf Hb) as (ic' & Heq & Hcoh & Htail).
    inversion Htail; subst. now exists ic'. }
  destruct Hfetch as [Hodd | ts exc fva tlb_fault _ Hf | ts half tlb1 ic1 _ Hf Hcomp
    | ts1 ts2 half tlb1 ic1 exc fva tlb_fault _ Hf1 Hcomp Hf2
    | ts1 ts2 half hi tlb1 ic1 tlb2 ic2 _ Hf1 Hcomp Hf2].
  - change (bv_bit (hart_pc h) 0 = false) in Halign.
    rewrite Hodd in Halign. discriminate.
  - rewrite <- (app_nil_r ts) in Hbus.
    destruct (Hlo _ _ _ Hf Hbus) as (ic & Hfault & _). discriminate.
  - rewrite <- (app_nil_r ts) in Hbus.
    destruct (Hlo _ _ _ Hf Hbus) as (ic & Heq & Hc & Hb).
    injection Heq as -> -> ->. inversion Hb; subst.
    exists ic. rewrite Hcomp. exact (conj eq_refl (conj Hc eq_refl)).
  - destruct (Hlo _ _ _ Hf1 Hbus) as (ic & Heq & Hc & Hb).
    injection Heq as -> -> ->.
    destruct (Hhi _ _ _ Hcomp Hc Hf2 Hb) as (ic_fault & Hfault & _). discriminate.
  - destruct (Hlo _ _ _ Hf1 Hbus) as (ic & Heq & Hc & Hb).
    injection Heq as -> -> ->.
    destruct (Hhi _ _ _ Hcomp Hc Hf2 Hb) as (ic' & Heq' & Hcoh & Hram).
    injection Heq' as -> -> ->. exists ic'. rewrite Hcomp. now repeat split.
Qed.

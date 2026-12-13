From Stdlib Require Import ZArith List Bool Lia.
From stdpp Require Import base numbers bitvector.definitions gmap.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart Decode.
From RocqVMProofs.SailEquiv Require Import BareFetch Bitfield RamChunks.

Open Scope Z_scope.

(** The existing fetch relation is intentionally nondeterministic on cache
    hits: [FetchHalf_ICacheHit] accepts any stored halfword. This module
    records a reusable RAM-coherent subrelation for exact fetch arguments. *)
Definition icache_byte_matches_ram (ram : RamState) (ic : ICacheState) : Prop :=
  forall pa b, ic !! pa = Some b -> b = default (Z_to_bv 8 0) (ram !! pa).

Definition icache_half_matches_ram (ram : RamState) (ic : ICacheState) : Prop :=
  forall pa h16, icache_lookup_half ic pa = Some h16 -> h16 = ram_half ram pa.

Lemma icache_byte_matches_ram_empty ram : icache_byte_matches_ram ram (∅ : ICacheState).
Proof. intros pa b H. change (None = Some b) in H. discriminate. Qed.

Definition ram_byte (ram : RamState) (pa : paddr) : byte :=
  default (Z_to_bv 8 0) (ram !! pa).

(* A fill preserves every already coherent byte, including those
   shared by a neighboring halfword. *)
Lemma icache_byte_matches_ram_insert_half ram ic pa h16 :
  icache_byte_matches_ram ram ic ->
  bv_extract 0 8 h16 = ram_byte ram pa ->
  bv_extract 8 8 h16 = ram_byte ram (bv_add_Z pa 1) ->
  icache_byte_matches_ram ram (icache_insert_half ic pa h16).
Proof.
  intros Hold Hlo Hhi q b Hlookup.
  unfold icache_insert_half in Hlookup.
  set (lo := bv_extract 0 8 h16) in *.
  set (hi := bv_extract 8 8 h16) in *.
  set (next := bv_add_Z pa 1) in *.
  destruct (decide (q = next)) as [-> | Hnot_hi].
  - rewrite (lookup_insert_eq (<[pa := lo]> ic) next hi) in Hlookup.
    injection Hlookup as <-. exact Hhi.
  - rewrite (lookup_insert_ne (<[pa := lo]> ic) next q hi) in Hlookup by congruence.
    destruct (decide (q = pa)) as [-> | Hnot_lo].
    + rewrite (lookup_insert_eq ic pa lo) in Hlookup.
      injection Hlookup as <-. exact Hlo.
    + rewrite (lookup_insert_ne ic pa q lo) in Hlookup by congruence.
      exact (Hold q b Hlookup).
Qed.

Lemma ram_half_bytes ram pa :
  ram_half ram pa =
    bv_concat 16 (ram_byte ram (bv_add_Z pa 1)) (ram_byte ram pa).
Proof.
  apply bv_eq. rewrite ram_half_payload, (concat_unsigned_add 8 8).
  change (mem_read_bytes ram pa 2) with
    (ram_byte ram pa :: ram_byte ram (bv_add_Z pa 1) :: nil).
  rewrite !little_endian_cons.
  cbn [little_endian_to_bv].
  unfold ram_byte. cbn. ring.
Qed.

Lemma icache_byte_matches_ram_implies_half ram ic :
  icache_byte_matches_ram ram ic -> icache_half_matches_ram ram ic.
Proof.
  intros Hcoh pa h16 Hhit.
  unfold icache_lookup_half in Hhit.
  destruct (ic !! pa) as [b0|] eqn:H0; [|discriminate].
  destruct (ic !! (bv_add_Z pa 1)) as [b1|] eqn:H1; [|discriminate].
  inversion Hhit; subst h16.
  pose proof (Hcoh pa b0 H0) as Hb0.
  pose proof (Hcoh (bv_add_Z pa 1) b1 H1) as Hb1.
  rewrite ram_half_bytes, Hb0, Hb1. reflexivity.
Qed.

Lemma icache_half_matches_ram_empty ram : icache_half_matches_ram ram (∅ : ICacheState).
Proof. apply icache_byte_matches_ram_implies_half, icache_byte_matches_ram_empty. Qed.

Lemma ram_half_byte_parts ram pa :
  bv_extract 0 8 (ram_half ram pa) = ram_byte ram pa /\
  bv_extract 8 8 (ram_half ram pa) = ram_byte ram (bv_add_Z pa 1).
Proof.
  rewrite ram_half_bytes. split.
  - rewrite (extract_concat_low 8 8 0 8) by lia.
    apply bv_eq. rewrite bv_extract_0_unsigned. apply bv_wrap_small, bv_unsigned_in_range.
  - rewrite (extract_concat_high 8 8 8).
    apply bv_eq. rewrite bv_extract_0_unsigned. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Lemma icache_insert_ram_half_preserves_bytes ram ic pa :
  icache_byte_matches_ram ram ic ->
  icache_byte_matches_ram ram (icache_insert_half ic pa (ram_half ram pa)).
Proof.
  intro Hold.
  destruct (ram_half_byte_parts ram pa) as [Hlo Hhi].
  eapply icache_byte_matches_ram_insert_half; eauto.
Qed.

Lemma icache_insert_ram_half_preserves_half_hits ram ic pa :
  icache_byte_matches_ram ram ic ->
  icache_half_matches_ram ram
    (icache_insert_half ic pa (ram_half ram pa)).
Proof.
  intro Hold.
  apply icache_byte_matches_ram_implies_half.
  now apply icache_insert_ram_half_preserves_bytes.
Qed.

(* Consume a Bare halfword fetch in front of any subsequent bus activity.
   A coherent cache hit and an actual RAM read produce the same halfword. *)
Lemma bare_coherent_fetch_half cfg cs tlb ic priv va base size ram
    txns res rest ram' :
  translation_active cs (effective_priv cs priv AccFetch) = false ->
  fetch_permission cfg cs priv va ->
  range_contains base size va W2 = true ->
  icache_byte_matches_ram ram ic ->
  fetch_half cfg cs tlb ic priv va txns res ->
  bus_txns_step (ram_bus_step base size) (txns ++ rest) ram ram' ->
  exists ic',
    res = HalfOk (ram_half ram va) tlb ic' /\
    icache_byte_matches_ram ram ic' /\
    bus_txns_step (ram_bus_step base size) rest ram ram'.
Proof.
  intros Hbare [Hpmp Hpma] Hrange Hcoherent Hfetch Hbus.
  destruct Hfetch as [ts exc Htrans | ts pa tlb' Htrans Hdenied
    | ts pa tlb' h16 Htrans Hp Hm Hhit | ts pa tlb' data Htrans Hp Hm
    | ts pa tlb' Htrans Hp Hm].
  - inversion Htrans; subst; try unfold eff in *; congruence.
  - inversion Htrans; subst; try unfold eff in *; try congruence.
    destruct Hdenied; congruence.
  - inversion Htrans; subst; try unfold eff in *; try congruence.
    pose proof (icache_byte_matches_ram_implies_half _ _ Hcoherent _ _ Hhit) as Hhalf.
    subst h16. exists ic. exact (conj eq_refl (conj Hcoherent Hbus)).
  - inversion Htrans; subst; try unfold eff in *; try congruence.
    inversion Hbus; subst.
    match goal with
    | Hread : ram_bus_step _ _ (BusLoad _ W2 RFetch) _ (BusOk _) _ |- _ =>
        inversion Hread; subst; try congruence
    end.
    eexists. split; [reflexivity |]. split.
    + now apply icache_insert_ram_half_preserves_bytes.
    + assumption.
  - inversion Htrans; subst; try unfold eff in *; try congruence.
    inversion Hbus; subst.
    match goal with
    | Hread : ram_bus_step _ _ (BusLoad _ W2 RFetch) _ BusFault _ |- _ =>
        inversion Hread; subst; simpl in *; congruence
    end.
Qed.

Theorem bare_coherent_fetch_result cfg h base size ram txns res ram' :
  bv_bit (hart_pc h) 0 = false ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  range_contains base size pc W2 = true ->
  (is_compressed (ram_half ram pc) = false ->
    fetch_permission cfg (hart_csr h) (hart_priv h) hi /\
    range_contains base size hi W2 = true) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr cfg h txns res ->
  bus_txns_step (ram_bus_step base size) txns ram ram' ->
  exists ic',
    res = (if is_compressed (ram_half ram pc) then
      FetchOk 2 (zext32 (ram_half ram pc)) (decode16 (ram_half ram pc)) (hart_tlb h) ic'
      else FetchOk 4 (ram_word32 ram pc) (decode32 (ram_word32 ram pc)) (hart_tlb h) ic') /\
    icache_byte_matches_ram ram ic' /\ ram' = ram.
Proof.
  intros Halign pc hi Hbare Hplo Hrlo Hhiperm Hcache Hfetch Hbus.
  assert (Hlo : forall txns res rest,
    fetch_half cfg (hart_csr h) (hart_tlb h) (hart_icache h) (hart_priv h) pc txns res ->
    bus_txns_step (ram_bus_step base size) (txns ++ rest) ram ram' ->
    exists ic', res = HalfOk (ram_half ram pc) (hart_tlb h) ic' /\
      icache_byte_matches_ram ram ic' /\ bus_txns_step (ram_bus_step base size) rest ram ram').
  { intros tt out rest Hf Hb.
    exact (bare_coherent_fetch_half _ _ _ _ _ _ _ _ _ _ _ _ _
      Hbare Hplo Hrlo Hcache Hf Hb). }
  assert (Hhi : forall ic txns res,
    is_compressed (ram_half ram pc) = false ->
    icache_byte_matches_ram ram ic ->
    fetch_half cfg (hart_csr h) (hart_tlb h) ic (hart_priv h) hi txns res ->
    bus_txns_step (ram_bus_step base size) txns ram ram' ->
    exists ic', res = HalfOk (ram_half ram hi) (hart_tlb h) ic' /\
      icache_byte_matches_ram ram ic' /\ ram' = ram).
  { intros ic tt out Hcomp Hc Hf Hb.
    destruct (Hhiperm Hcomp) as [Hphi Hrhi].
    rewrite <- (app_nil_r tt) in Hb.
    destruct (bare_coherent_fetch_half _ _ _ _ _ _ _ _ _ _ _ _ _
      Hbare Hphi Hrhi Hc Hf Hb) as (ic' & Heq & Hcoh & Htail).
    inversion Htail; subst. now exists ic'. }
  destruct Hfetch as [Hodd | ts exc fva tlb_fault _ Hf | ts lo tlb1 ic1 _ Hf Hcomp
    | ts1 ts2 lo tlb1 ic1 exc fva tlb_fault _ Hf1 Hcomp Hf2
    | ts1 ts2 lo hi' tlb1 ic1 tlb2 ic2 _ Hf1 Hcomp Hf2].
  - congruence.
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
    destruct (Hhi _ _ _ Hcomp Hc Hf2 Hb) as (ic' & Heq & Hcoh & Hram).
    injection Heq as -> -> ->. exists ic'. rewrite Hcomp. now repeat split.
Qed.

(* Canonical bus-backed witnesses record the exact cache updates as well
   as the instruction bits. The universal result above also covers hits. *)
Theorem bare_fetch16_preserves_cache cfg h ram base size :
  let pc := hart_pc h in
  bv_bit pc 0 = false ->
  is_compressed (ram_half ram pc) = true ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  range_contains base size pc W2 = true ->
  icache_byte_matches_ram ram (hart_icache h) ->
  let txns := [ram_read_txn ram RFetch (pc, W2)] in
  let ic := icache_insert_half (hart_icache h) pc (ram_half ram pc) in
  fetch_instr cfg h txns
    (FetchOk 2 (zext32 (ram_half ram pc)) (decode16 (ram_half ram pc)) (hart_tlb h) ic) /\
  bus_txns_step (ram_bus_step base size) txns ram ram /\
  icache_byte_matches_ram ram ic.
Proof.
  intros pc Halign Hcompressed Hbare Hperm Hrange Hcache txns ic.
  split.
  - eapply Fetch_Compressed; [exact Halign | | exact Hcompressed].
    now apply fetch_half_bare.
  - split.
    + unfold txns. cbn [ram_read_txn].
      econstructor; [now apply Ram_Load | constructor].
    + now apply icache_insert_ram_half_preserves_bytes.
Qed.

Theorem bare_fetch32_preserves_cache cfg h ram base size :
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  bv_bit pc 0 = false ->
  is_compressed (ram_half ram pc) = false ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  icache_byte_matches_ram ram (hart_icache h) ->
  let ic1 := icache_insert_half (hart_icache h) pc (ram_half ram pc) in
  let ic2 := icache_insert_half ic1 hi (ram_half ram hi) in
  fetch_instr cfg h (fetch32_txns ram pc)
    (FetchOk 4 (ram_word32 ram pc) (decode32 (ram_word32 ram pc)) (hart_tlb h) ic2) /\
  bus_txns_step (ram_bus_step base size) (fetch32_txns ram pc) ram ram /\
  icache_byte_matches_ram ram ic2.
Proof.
  intros pc hi Halign Hword Hbare Hlo Hhi Hrlo Hrhi Hcache ic1 ic2.
  destruct (fetch32_bare_ram_exact_cache cfg h ram base size
    Halign Hword Hbare Hlo Hhi Hrlo Hrhi) as [Hfetch Hbus].
  split; [exact Hfetch |]. split; [exact Hbus |].
  now apply icache_insert_ram_half_preserves_bytes, icache_insert_ram_half_preserves_bytes.
Qed.

(* Stores outside cached instruction bytes keep the next boundary coherent,
   including stores whose bytes are later drained one at a time. *)
Lemma ram_store_outside_cache_preserves_coherence base size a w data ram v ram' ic :
  bv_unsigned a + width_bytes_Z w < bv_modulus 64 ->
  ram_bus_step base size (BusStore a w data) ram (BusOk v) ram' ->
  (forall p b, ic !! p = Some b ->
    bv_unsigned p < bv_unsigned a \/
    bv_unsigned a + width_bytes_Z w <= bv_unsigned p) ->
  icache_byte_matches_ram ram ic ->
  icache_byte_matches_ram ram' ic.
Proof.
  intros Hnowrap Hstep Hout Hcoh p b Hcached.
  pose proof (ram_store_frame _ _ _ _ _ _ _ _ _ Hnowrap Hstep (Hout _ _ Hcached)) as Hframe.
  exact (eq_trans (Hcoh _ _ Hcached) (f_equal (default (Z_to_bv 8 0)) (eq_sym Hframe))).
Qed.

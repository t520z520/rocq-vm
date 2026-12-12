(** Cache endpoint determinism of successful coherent direct RAM fetches. *)
From Stdlib Require Import List ZArith Program.Equality.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart Decode.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary BareFetch
  ScalarAccessSourceFetchReadPrefix ScalarAccessSourceTranslationDeterminism
  ScalarAccessSourceRamTrace.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_insert_coherent_hit_ram_half ram ic pa lo :
  icache_byte_matches_ram ram ic ->
  icache_lookup_half ic pa = Some lo ->
  icache_insert_half ic pa (ram_half ram pa) = ic.
Proof.
  intros Hcoherent Hhit.
  unfold icache_lookup_half in Hhit.
  destruct (ic !! pa) as [b0|] eqn:H0; [|discriminate].
  destruct (ic !! bv_add_Z pa 1) as [b1|] eqn:H1; [|discriminate].
  destruct (ram_half_byte_parts ram pa) as [Hlo Hhi].
  unfold icache_insert_half. rewrite Hlo, Hhi.
  pose proof (Hcoherent pa b0 H0) as Hb0.
  pose proof (Hcoherent (bv_add_Z pa 1) b1 H1) as Hb1.
  change (b0 = ram_byte ram pa) in Hb0.
  change (b1 = ram_byte ram (bv_add_Z pa 1)) in Hb1.
  rewrite <- Hb0, <- Hb1.
  rewrite (insert_id _ _ _ H0). exact (insert_id _ _ _ H1).
Qed.

(** The two ways of serving a successful coherent halfword have the same
    cache update. A hit makes the canonical fill idempotent. *)
Local Lemma scalar_source_half_fetch_canonical_cache cfg cs tlb ic priv va base size ram
    txns res suffix final :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains base size pa W2 = true) ->
  icache_byte_matches_ram ram ic ->
  fetch_half_using translate_addr_direct cfg cs tlb ic priv va txns res ->
  bus_txns_step (ram_bus_step base size) (txns ++ suffix) ram final ->
  match res with
  | HalfFault _ _ _ => True
  | HalfOk lo tlb' ic' =>
      exists pa walk,
        translate_addr_direct cfg cs tlb priv AccFetch va walk (TransOk pa tlb') /\
        bus_txns_step (ram_bus_step base size) walk ram ram /\
        lo = ram_half ram pa /\
        ic' = icache_insert_half ic pa (ram_half ram pa) /\
        icache_byte_matches_ram ram ic' /\
        bus_txns_step (ram_bus_step base size) suffix ram final
  end.
Proof.
  intros Hrange Hcache Hfetch Hbus.
  destruct Hfetch as [walk exc Htrans | walk pa tlb' Htrans Hdenied
    | walk pa tlb' lo Htrans Hpmp Hpma Hhit | walk pa tlb' data Htrans Hpmp Hpma
    | walk pa tlb' Htrans Hpmp Hpma]; try exact I.
  - destruct (scalar_ram_read_prefix base size walk suffix ram final
      (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans)
      Hbus) as [Hwalk Hsuffix].
    exists pa, walk.
    split; [exact Htrans|]. split; [exact Hwalk|].
    split; [exact (icache_byte_matches_ram_implies_half _ _ Hcache _ _ Hhit)|].
    split; [symmetry; eapply scalar_insert_coherent_hit_ram_half; eassumption|].
    exact (conj Hcache Hsuffix).
  - rewrite <- app_assoc in Hbus. cbn [app] in Hbus.
    destruct (scalar_ram_read_prefix base size walk _ ram final
      (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans)
      Hbus) as [Hwalk Hrest].
    destruct (scalar_ram_load_trace_head base size pa W2 RFetch ram (BusOk data) suffix final
      Hrest) as (Hreply & Hsuffix).
    rewrite (Hrange pa Hpma) in Hreply. injection Hreply as ->.
    exists pa, walk. split; [exact Htrans|]. split; [exact Hwalk|].
    split; [reflexivity|]. split; [reflexivity|].
    exact (conj (icache_insert_ram_half_preserves_bytes ram ic pa Hcache) Hsuffix).
Qed.

Local Lemma scalar_source_coherent_successful_half_fetch_deterministic
    cfg cs tlb ic priv va base size ram
    txns1 lo1 tlb1 ic1 txns2 lo2 tlb2 ic2 suffix1 suffix2 final1 final2 :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains base size pa W2 = true) ->
  icache_byte_matches_ram ram ic ->
  fetch_half_using translate_addr_direct cfg cs tlb ic priv va txns1 (HalfOk lo1 tlb1 ic1) ->
  fetch_half_using translate_addr_direct cfg cs tlb ic priv va txns2 (HalfOk lo2 tlb2 ic2) ->
  bus_txns_step (ram_bus_step base size) (txns1 ++ suffix1) ram final1 ->
  bus_txns_step (ram_bus_step base size) (txns2 ++ suffix2) ram final2 ->
  lo1 = lo2 /\ tlb1 = tlb2 /\ ic1 = ic2 /\
  icache_byte_matches_ram ram ic1 /\
  bus_txns_step (ram_bus_step base size) suffix1 ram final1 /\
  bus_txns_step (ram_bus_step base size) suffix2 ram final2.
Proof.
  intros Hrange Hcache Hfetch1 Hfetch2 Hbus1 Hbus2.
  destruct (scalar_source_half_fetch_canonical_cache cfg cs tlb ic priv va base size ram
    txns1 (HalfOk lo1 tlb1 ic1) suffix1 final1 Hrange Hcache Hfetch1 Hbus1)
    as (pa1 & walk1 & Htrans1 & Hwalk1 & Hlo1 & Hic1 & Hcoherent1 & Hsuffix1).
  destruct (scalar_source_half_fetch_canonical_cache cfg cs tlb ic priv va base size ram
    txns2 (HalfOk lo2 tlb2 ic2) suffix2 final2 Hrange Hcache Hfetch2 Hbus2)
    as (pa2 & walk2 & Htrans2 & Hwalk2 & Hlo2 & Hic2 & _ & Hsuffix2).
  destruct (scalar_source_direct_translation_ram_deterministic base size ram cfg cs tlb priv
    AccFetch va walk1 (TransOk pa1 tlb1) walk2 (TransOk pa2 tlb2)
    Htrans1 Htrans2 Hwalk1 Hwalk2) as [_ Heq].
  injection Heq as -> ->.
  exact (conj (eq_trans Hlo1 (eq_sym Hlo2))
    (conj eq_refl (conj (eq_trans Hic1 (eq_sym Hic2))
      (conj Hcoherent1 (conj Hsuffix1 Hsuffix2))))).
Qed.

Theorem scalar_source_coherent_base_fetch_icache_deterministic
    cfg h base size ram txns1 raw1 tlb1 out1 txns2 raw2 tlb2 out2 final1 final2 :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains base size pa W2 = true) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct cfg h txns1 (FetchOk 4 raw1 (decode32 raw1) tlb1 out1) ->
  fetch_instr_direct cfg h txns2 (FetchOk 4 raw2 (decode32 raw2) tlb2 out2) ->
  bus_txns_step (ram_bus_step base size) txns1 ram final1 ->
  bus_txns_step (ram_bus_step base size) txns2 ram final2 ->
  out1 = out2.
Proof.
  intros Hrange Hcache Hfetch1 Hfetch2 Hbus1 Hbus2.
  dependent destruction Hfetch1.
  dependent destruction Hfetch2.
  lazymatch type of Hbus1 with
  | bus_txns_step _ (?txns_lo1 ++ ?txns_hi1) _ _ =>
    lazymatch type of Hbus2 with
    | bus_txns_step _ (?txns_lo2 ++ ?txns_hi2) _ _ =>
      lazymatch goal with
      | Hlo1 : fetch_half_using _ _ _ _ _ _ _ txns_lo1 (HalfOk ?lo1 ?tlb_lo1 ?ic_lo1),
        Hlo2 : fetch_half_using _ _ _ _ _ _ _ txns_lo2 (HalfOk ?lo2 ?tlb_lo2 ?ic_lo2) |- _ =>
          destruct (scalar_source_coherent_successful_half_fetch_deterministic
            cfg (hart_csr h) (hart_tlb h) (hart_icache h) (hart_priv h) (hart_pc h)
            base size ram txns_lo1 lo1 tlb_lo1 ic_lo1 txns_lo2 lo2 tlb_lo2 ic_lo2
            txns_hi1 txns_hi2 final1 final2 Hrange Hcache Hlo1 Hlo2 Hbus1 Hbus2)
            as (_ & Htlb & Hic & Hcache_lo & Hbus_hi1 & Hbus_hi2);
          subst tlb_lo2 ic_lo2;
          rewrite <- (app_nil_r txns_hi1) in Hbus_hi1;
          rewrite <- (app_nil_r txns_hi2) in Hbus_hi2;
          lazymatch goal with
          | Hhi1 : fetch_half_using _ _ _ _ _ _ ?va txns_hi1 (HalfOk ?hi1 ?tail_tlb1 ?out1),
            Hhi2 : fetch_half_using _ _ _ _ _ _ _ txns_hi2 (HalfOk ?hi2 ?tail_tlb2 ?out2)
            |- ?out1 = ?out2 =>
            destruct (scalar_source_coherent_successful_half_fetch_deterministic
              cfg (hart_csr h) tlb_lo1 ic_lo1 (hart_priv h) va base size ram
              txns_hi1 hi1 tail_tlb1 out1 txns_hi2 hi2 tail_tlb2 out2 [] [] final1 final2
              Hrange Hcache_lo Hhi1 Hhi2 Hbus_hi1 Hbus_hi2)
              as (_ & _ & Hfinal_cache & _);
            exact Hfinal_cache
          end
      end
    end
  end.
Qed.

Theorem scalar_source_coherent_compressed_fetch_icache_deterministic
    cfg h base size ram txns1 raw1 op1 tlb1 out1 txns2 raw2 op2 tlb2 out2 final1 final2 :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains base size pa W2 = true) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct cfg h txns1 (FetchOk 2 raw1 op1 tlb1 out1) ->
  fetch_instr_direct cfg h txns2 (FetchOk 2 raw2 op2 tlb2 out2) ->
  bus_txns_step (ram_bus_step base size) txns1 ram final1 ->
  bus_txns_step (ram_bus_step base size) txns2 ram final2 ->
  out1 = out2.
Proof.
  intros Hrange Hcache Hfetch1 Hfetch2 Hbus1 Hbus2.
  dependent destruction Hfetch1.
  dependent destruction Hfetch2.
  match goal with
  | Hlo1 : fetch_half_using _ _ _ _ _ _ _ ?xs (HalfOk ?lo1 ?t1 out1),
    Hlo2 : fetch_half_using _ _ _ _ _ _ _ ?ys (HalfOk ?lo2 ?t2 out2) |- _ =>
      rewrite <- (app_nil_r xs) in Hbus1;
      rewrite <- (app_nil_r ys) in Hbus2;
      destruct (scalar_source_coherent_successful_half_fetch_deterministic
        cfg (hart_csr h) (hart_tlb h) (hart_icache h) (hart_priv h) (hart_pc h)
        base size ram xs lo1 t1 out1 ys lo2 t2 out2
        [] [] final1 final2 Hrange Hcache Hlo1 Hlo2 Hbus1 Hbus2)
        as (_ & _ & Hactual & _);
      exact Hactual
  end.
Qed.

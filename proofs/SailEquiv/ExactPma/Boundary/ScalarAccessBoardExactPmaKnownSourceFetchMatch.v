(** * Recover a matching sampled Sail fetch from an already served source fetch *)
From Stdlib Require Import List ZArith Lia Program.Equality.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge ClockBridge IrqEquivUpdateFull
  ICacheBoundary BareFetch ScalarAccessSourceFetchReadPrefix
  ScalarAccessSourceFetchObservationDeterminism ScalarAccessSourceTranslationDeterminism
  ScalarAccessSourceRamTrace ScalarAccessBoardSourceFetchTotal ScalarAccessBoardFetchReplay ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaBoundary ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan.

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

Theorem scalar_source_coherent_base_fetch_cache_deterministic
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

(** Recover a matched sampled Sail fetch from an already served base
    instruction fetch. The matched schedule may choose a different set of
    bus reads, but its source raw word, TLB, and instruction cache agree. *)
Theorem scalar_exact_board_sampled_base_fetch_matches_known_source
    sys h s source_txns raw tlb ic before_end :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let ram := sys_ram sys in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  is_aligned (hart_pc h) W2 = true ->
  fetch_instr_direct cfg h source_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus source_txns ram before_end ->
  before_end = ram /\
  exists matched_txns fetched trace,
    Forall scalar_ram_load_store_success matched_txns /\
    scalar_exact_board_fetch_match h sampled (sys_rom sys) ram matched_txns
      (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched trace.
Proof.
  intros board cfg ram bus sampled Hboundary Hpaging Hsatp Hlegal Hcache Haligned Hsource Hbus.
  destruct (scalar_exact_board_sampled_fetch_matches_source sys h s source_txns
    (FetchOk 4 raw (decode32 raw) tlb ic) before_end
    Hboundary Hpaging Hsatp Hlegal Hcache Haligned Hsource Hbus)
    as (Hram & matched_txns & paired & result & matched_tlb & fetched & trace &
      Hobservation & Hsafe & Hmatched).
  split; [exact Hram|].
  destruct paired as [len raw' decoded' paired_tlb paired_ic|exc va fault_tlb];
    cbn [scalar_source_fetch_observation] in Hobservation; [|discriminate].
  injection Hobservation as Hlen Hraw Hdecoded Htlb.
  subst len raw' decoded' paired_tlb.
  pose proof Hmatched as (Hpaired & Hmatched_bus & Hagree & _).
  assert (Hrange : forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains (vb_ram_base board) (vb_ram_size board) pa W2 = true).
  { intro pa. exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
      0x80000000 0 pa W2 ltac:(lia))). }
  pose proof (scalar_source_coherent_base_fetch_cache_deterministic
    cfg h (vb_ram_base board) (vb_ram_size board) ram
    source_txns raw tlb ic matched_txns raw tlb paired_ic before_end ram
    Hrange Hcache Hsource Hpaired Hbus Hmatched_bus) as Hic.
  subst paired_ic.
  assert (Hresult : result = ST.F_Base raw /\ matched_tlb = tlb).
  { inversion Hagree. split; reflexivity. }
  destruct Hresult as [-> ->].
  exists matched_txns, fetched, trace. exact (conj Hsafe Hmatched).
Qed.

(** Keep the caller's served source schedule in the match. The generated
    fetch witnesses the same outcome, independent of which coherent source
    reads were served from the cache. *)
Corollary scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s source_txns raw tlb ic before_end :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let ram := sys_ram sys in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  is_aligned (hart_pc h) W2 = true ->
  fetch_instr_direct cfg h source_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus source_txns ram before_end ->
  before_end = ram /\
  exists fetched trace,
    Forall scalar_ram_load_store_success source_txns /\
    scalar_exact_board_fetch_match h sampled (sys_rom sys) ram source_txns
      (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched trace.
Proof.
  intros board cfg ram bus sampled Hboundary Hpaging Hsatp Hlegal Hcache Haligned Hsource Hbus.
  destruct (scalar_exact_board_sampled_base_fetch_matches_known_source
    sys h s source_txns raw tlb ic before_end
    Hboundary Hpaging Hsatp Hlegal Hcache Haligned Hsource Hbus)
    as (Hram & matched_txns & fetched & trace & _ & Hmatch).
  split; [exact Hram|]. subst before_end.
  destruct Hmatch as (_ & _ & Hactual).
  exists fetched, trace. split.
  - exact (scalar_exact_board_fetch_trace_success h ram source_txns _ Hsource Hbus).
  - exact (conj Hsource (conj Hbus Hactual)).
Qed.

(** * Matched source and Sail fetch at any even PC on the fixed board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv FenceEquiv
  SailPhysicalBus SailScalarPhysicalBus BareFetch RamChunks JumpAlignment
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache ScalarAccessBoardFetchReplay
  ScalarAccessSourceTranslationTotal ScalarAccessBoardSourceTranslationFault
  ICacheBoundary ScalarAccessBoardSourceFetchTotal ScalarAccessBoardFetchAperture
  ScalarAccessBoardMatchedRamFetch ScalarAccessBoardCoherentRvcAnyEven
  ScalarAccessBoardLowFetchFault ScalarAccessBoardHighFetchFault
  ScalarAccessBoardTranslationFetchTrap
  ScalarAccessBoardLowFetchProtection ScalarAccessBoardHighFetchProtection
  ScalarAccessOrdinaryTrapHandler ScalarAccessSourceRamTrace
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_coherent_fetch_total_callback hid h rom ram :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let mem := mkSailPhysicalMemory rom ram in
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  is_aligned pc W2 = true ->
  exists txns source result final_tlb,
    Forall scalar_ram_load_store_success txns /\
    scalar_board_fetch_agrees final_tlb source result /\
    forall s,
      R_hart h s ->
      R_scalar_direct_translation_cache (hart_tlb h) s ->
      scalar_board_sv39_controls s ->
      sail_misa_c_enabled s ->
      fetch_instr_direct cfg h txns source /\
      bus_txns_step bus txns ram ram /\
      exists fetched trace,
        sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
          (s, mem) result (fetched, mem) trace /\
        R_hart (set_tlb h final_tlb) fetched /\
        R_scalar_direct_translation_cache final_tlb fetched /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv bus mem Hpaging Hsatp Hlegal Hcoherent Halign.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (ScalarAccessBoardCoherentRvcAnyEven.scalar_pc_half_aligned_rem4_cases pc Halign) as Hrem.
  pose proof (scalar_full_sail_board_pte_pma_denial_reflects hid) as Hreflect.
  destruct (scalar_sail_board_direct_translation_total 0x80000000 hid cs (hart_tlb h)
    priv AccFetch pc ram Hsize) as (low_walk & low & Hlow & Hlow_bus & Hlow_ok).
  destruct low as [low_pa tlb1|exc].
  2: { pose proof (scalar_direct_fetch_translation_exception _ _ _ _ _ _ _ Hlow) as Hkind.
       exists low_walk, (FetchFault exc pc (hart_tlb h)),
         (ST.F_Error (scalar_address_exception_context (scalar_sail_fetch_exception exc) pc)),
         (hart_tlb h).
       split; [exact Hlow_ok|]. split; [now constructor|].
       intros s Hrel Hcache Hcontrols HC.
       assert (Halignment : Z.rem (bv_unsigned pc) 4 = 0 \/
         (Z.rem (bv_unsigned pc) 4 = 2 /\ sail_misa_c_enabled s)) by tauto.
       destruct (scalar_sail_board_low_fetch_translation_fault 0x80000000 hid h s rom ram
         low_walk exc Hsize Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Hreflect
         Halignment Hlow Hlow_bus) as (Hsource & trace & context & Hfetch & _ & trap & Hkind' & ->).
       rewrite (ScalarAccessBoardTranslationFetchTrap.scalar_address_exception_unique _ _ _ Hkind' Hkind)
         in Hfetch.
       split; [exact Hsource|]. split; [exact Hlow_bus|]. exists s, trace.
       assert (Hsame : set_tlb h (hart_tlb h) = h) by (destruct h; reflexivity).
       rewrite Hsame. exact (conj Hfetch (conj Hrel (conj Hcache (fun _ _ => eq_refl)))). }
  assert (Hlow_protection :
    pmp_check (csr_pmp cs) priv low_pa W2 AccFetch = false \/
    pma_check_access cfg low_pa W2 AccFetch false false = None ->
    exists txns source result final_tlb,
      Forall scalar_ram_load_store_success txns /\
      scalar_board_fetch_agrees final_tlb source result /\
      forall s,
        R_hart h s ->
        R_scalar_direct_translation_cache (hart_tlb h) s ->
        scalar_board_sv39_controls s ->
        sail_misa_c_enabled s ->
        fetch_instr_direct cfg h txns source /\
        bus_txns_step bus txns ram ram /\
        exists fetched trace,
          sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
            (s, mem) result (fetched, mem) trace /\
          R_hart (set_tlb h final_tlb) fetched /\
          R_scalar_direct_translation_cache final_tlb fetched /\
          (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s)).
  { intros Hdenial.
    exists low_walk, (FetchFault ExcInstrAccessFault pc tlb1),
      (ST.F_Error (scalar_address_exception_context (ST.E_Fetch_Access_Fault tt) pc)), tlb1.
    split; [exact Hlow_ok|]. split; [constructor; constructor|].
    intros s Hrel Hcache Hcontrols HC.
    destruct (scalar_sail_board_low_fetch_protection_fault hid h s rom ram low_pa tlb1 low_walk
      Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Hrem HC Hlow Hlow_bus Hdenial)
      as (Hsource & fetched & trace & Hfetch & _ & Hhart & Hcache' & Hframe).
    split; [exact Hsource|]. split; [exact Hlow_bus|]. exists fetched, trace.
    exact (conj Hfetch (conj Hhart (conj Hcache' Hframe))). }
  destruct (pmp_check (csr_pmp cs) priv low_pa W2 AccFetch) eqn:Hlow_pmp.
  2: { exact (Hlow_protection (or_introl eq_refl)). }
  destruct (pma_check_access cfg low_pa W2 AccFetch false false) as [attrs|] eqn:Hlow_pma.
  2: { exact (Hlow_protection (or_intror eq_refl)). }
  assert (Hlow_allowed : pma_check_access cfg low_pa W2 AccFetch false false <> None)
    by congruence.
  assert (Hlow_range : range_contains (vb_ram_base board) (vb_ram_size board) low_pa W2 = true)
    by exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
      0x80000000 hid low_pa W2 Hsize) Hlow_allowed).
  assert (Hword : Z.rem (bv_unsigned pc) 4 = 0 ->
    range_contains (vb_ram_base board) (vb_ram_size board) low_pa W4 = true /\
    pmp_check (csr_pmp cs) priv low_pa W4 AccFetch = true).
  { intros Hzero.
    exact (scalar_board_fetch_translated_word_checks 0x80000000 hid cs priv pc low_pa
      (hart_tlb h) tlb1 low_walk Hsize eq_refl Hzero Hlow Hlow_range Hlow_pmp). }
  assert (Hsuccess : (Z.rem (bv_unsigned pc) 4 = 2 -> is_compressed (ram_half ram low_pa) = false ->
      exists high_pa high_tlb high_walk,
        translate_addr_direct cfg cs tlb1 priv AccFetch (bv_add_Z pc 2)
          high_walk (TransOk high_pa high_tlb) /\
        bus_txns_step bus high_walk ram ram /\
        range_contains (vb_ram_base board) (vb_ram_size board) high_pa W2 = true /\
        pmp_check (csr_pmp cs) priv high_pa W2 AccFetch = true) ->
    exists txns source result final_tlb,
      Forall scalar_ram_load_store_success txns /\
      scalar_board_fetch_agrees final_tlb source result /\
      forall s,
        R_hart h s ->
        R_scalar_direct_translation_cache (hart_tlb h) s ->
        scalar_board_sv39_controls s ->
        sail_misa_c_enabled s ->
        fetch_instr_direct cfg h txns source /\
        bus_txns_step bus txns ram ram /\
        exists fetched trace,
          sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
            (s, mem) result (fetched, mem) trace /\
          R_hart (set_tlb h final_tlb) fetched /\
          R_scalar_direct_translation_cache final_tlb fetched /\
          (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s)).
  { intro Hhigh.
    destruct (scalar_sail_board_coherent_ram_fetch_callback
      0x80000000 hid h rom ram low_pa tlb1 low_walk Hsize Hpaging Hsatp Hlegal Hcoherent Halign
      Hlow Hlow_bus Hword (fun _ => conj Hlow_range Hlow_pmp) Hhigh) as
      (len & raw & decoded & tlb & ic & txns & result & Hshape & Hcallback & Hok).
    exists txns, (FetchOk len raw decoded tlb ic), result, tlb.
    split; [exact Hok|]. split; [|exact Hcallback].
    destruct Hshape as [(_ & -> & -> & -> & ->)|(_ & -> & -> & ->)]; constructor. }
  destruct Hrem as [Hrem | Hrem].
  { apply Hsuccess. intros Htwo _. congruence. }
  destruct (is_compressed (ram_half ram low_pa)) eqn:Hcompressed.
  { apply Hsuccess. intros _ Hnotcomp. congruence. }
  destruct (scalar_sail_board_direct_translation_total 0x80000000 hid cs tlb1 priv AccFetch
    (bv_add_Z pc 2) ram Hsize) as (high_walk & high & Hhigh & Hhigh_bus & Hhigh_ok).
  assert (Htrace_ok : Forall scalar_ram_load_store_success
    ((low_walk ++ [ram_read_txn ram RFetch (low_pa, W2)]) ++ high_walk)).
  { apply Forall_app. split; [|exact Hhigh_ok].
    apply Forall_app. split; [exact Hlow_ok|].
    constructor; [apply scalar_ram_read_txn_success|constructor]. }
  destruct high as [high_pa tlb2|exc].
  2: { pose proof (scalar_direct_fetch_translation_exception _ _ _ _ _ _ _ Hhigh) as Hkind.
       exists ((low_walk ++ [ram_read_txn ram RFetch (low_pa, W2)]) ++ high_walk),
         (FetchFault exc (bv_add_Z pc 2) tlb1),
         (ST.F_Error (scalar_address_exception_context
           (scalar_sail_fetch_exception exc) (bv_add_Z pc 2))), tlb1.
       split; [exact Htrace_ok|]. split; [now constructor|].
       intros s Hrel Hcache Hcontrols HC.
       destruct (scalar_sail_board_high_fetch_translation_fault 0x80000000 hid h s rom ram
         low_pa tlb1 low_walk high_walk exc Hsize Hrel Hcache Hpaging Hsatp Hcontrols Hlegal
         Hreflect Hrem HC Hcompressed Hlow Hhigh Hlow_bus Hhigh_bus Hlow_range Hlow_pmp)
         as (Hsource & Hbus & fetched & trace & context & Hfetch & _ & Hhart & Htlb & Hframe & trap & Hkind' & ->).
       rewrite (ScalarAccessBoardTranslationFetchTrap.scalar_address_exception_unique _ _ _ Hkind' Hkind)
         in Hfetch.
       split; [exact Hsource|]. split; [exact Hbus|]. exists fetched, trace.
       exact (conj Hfetch (conj Hhart (conj Htlb Hframe))). }
  assert (Hhigh_checks :
    (range_contains (vb_ram_base board) (vb_ram_size board) high_pa W2 = true /\
     pmp_check (csr_pmp cs) priv high_pa W2 AccFetch = true) \/
    (pmp_check (csr_pmp cs) priv high_pa W2 AccFetch = false \/
     pma_check_access cfg high_pa W2 AccFetch false false = None)).
  { destruct (pmp_check (csr_pmp cs) priv high_pa W2 AccFetch) eqn:Hpmp; [|right; now left].
    destruct (pma_check_access cfg high_pa W2 AccFetch false false) as [attrs'|] eqn:Hpma; [|right; now right].
    left. split; [|reflexivity].
    assert (Hhigh_allowed : pma_check_access cfg high_pa W2 AccFetch false false <> None)
      by congruence.
    exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
      0x80000000 hid high_pa W2 Hsize) Hhigh_allowed). }
  destruct Hhigh_checks as [[Hhigh_range Hhigh_pmp]|Hdeny].
  - apply Hsuccess. intros _ _.
    exists high_pa, tlb2, high_walk. tauto.
  - exists ((low_walk ++ [ram_read_txn ram RFetch (low_pa, W2)]) ++ high_walk),
      (FetchFault ExcInstrAccessFault (bv_add_Z pc 2) tlb2),
      (ST.F_Error (scalar_address_exception_context (ST.E_Fetch_Access_Fault tt) (bv_add_Z pc 2))),
      tlb2.
    split; [exact Htrace_ok|]. split; [constructor; constructor|].
    intros s Hrel Hcache Hcontrols HC.
    destruct (scalar_sail_board_high_fetch_protection_fault hid h s rom ram
      low_pa high_pa tlb1 tlb2 low_walk high_walk Hrel Hcache Hpaging Hsatp Hcontrols Hlegal
      Hrem HC Hcompressed Hlow Hhigh Hlow_bus Hhigh_bus Hlow_range Hlow_pmp Hdeny)
      as (Hsource & Hbus & fetched & trace & Hfetch & _ & Hhart & Htlb & Hframe).
    split; [exact Hsource|]. split; [exact Hbus|]. exists fetched, trace.
    exact (conj Hfetch (conj Hhart (conj Htlb Hframe))).
Qed.

Theorem scalar_sail_board_fetch_total_callback hid h rom ram :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let mem := mkSailPhysicalMemory rom ram in
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  hart_icache h = ∅ ->
  is_aligned pc W2 = true ->
  exists txns source result final_tlb,
    Forall scalar_ram_load_store_success txns /\
    scalar_board_fetch_agrees final_tlb source result /\
    forall s,
      R_hart h s ->
      R_scalar_direct_translation_cache (hart_tlb h) s ->
      scalar_board_sv39_controls s ->
      sail_misa_c_enabled s ->
      fetch_instr_direct cfg h txns source /\
      bus_txns_step bus txns ram ram /\
      exists fetched trace,
        sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
          (s, mem) result (fetched, mem) trace /\
        R_hart (set_tlb h final_tlb) fetched /\
        R_scalar_direct_translation_cache final_tlb fetched /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv bus mem Hpaging Hsatp Hlegal Hempty Halign.
  assert (Hcoherent : icache_byte_matches_ram ram (hart_icache h)).
  { rewrite Hempty. apply icache_byte_matches_ram_empty. }
  exact (scalar_sail_board_coherent_fetch_total_callback hid h rom ram Hpaging Hsatp Hlegal Hcoherent Halign).
Qed.

Theorem scalar_sail_board_fetch_total hid h s rom ram :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  hart_icache h = ∅ ->
  is_aligned pc W2 = true ->
  sail_misa_c_enabled s ->
  exists txns source result final_tlb fetched trace,
    fetch_instr_direct cfg h txns source /\
    bus_txns_step bus txns ram ram /\
    Forall scalar_ram_load_store_success txns /\
    scalar_board_fetch_agrees final_tlb source result /\
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) result (fetched, mem) trace /\
    R_hart (set_tlb h final_tlb) fetched /\
    R_scalar_direct_translation_cache final_tlb fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv bus mem Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Hempty Halign HC.
  destruct (scalar_sail_board_fetch_total_callback hid h rom ram
    Hpaging Hsatp Hlegal Hempty Halign) as (txns & source & result & tlb & Hok & Hmatch & Hrun).
  destruct (Hrun s Hrel Hcache Hcontrols HC) as (Hsource & Hbus & fetched & trace & Hframe).
  exists txns, source, result, tlb, fetched, trace.
  exact (conj Hsource (conj Hbus (conj Hok (conj Hmatch Hframe)))).
Qed.

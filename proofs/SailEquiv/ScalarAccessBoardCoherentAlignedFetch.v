(** * Coherent aligned base fetch with independent source halfword choices *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus BareFetch RamChunks FenceEquiv
  ICacheBoundary ScalarAccessBoardFetchPermissions ScalarAccessFetchHalfPermissions
  ScalarAccessPagedFetch ScalarAccessPagedFetchDirect ScalarAccessDirectTranslationCache
  ScalarAccessBoardTranslationProfile
  ScalarAccessSourceTranslation ScalarAccessBoardSourceWalk ScalarAccessBootPma PmpEquiv
  PCBridge ClockBridge
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan Sv39EquivWalkBody.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_coherent_half_cache ram ic pa (hit : bool) :=
  if hit then ic else icache_insert_half ic pa (ram_half ram pa).

Definition scalar_coherent_half_trace ram pa walk (hit : bool) :=
  if hit then walk else walk ++ [ram_read_txn ram RFetch (pa, W2)].

Local Lemma scalar_source_coherent_fetch_half cfg cs priv tlb tc ic ram base size
    va pa walk hit :
  translate_addr_direct cfg cs tlb priv AccFetch va walk (TransOk pa tc) ->
  bus_txns_step (ram_bus_step base size) walk ram ram ->
  range_contains base size pa W2 = true ->
  fetch_permission cfg cs priv pa ->
  icache_byte_matches_ram ram ic ->
  (hit = true -> exists halfword, icache_lookup_half ic pa = Some halfword) ->
  fetch_half_using translate_addr_direct cfg cs tlb ic priv va
    (scalar_coherent_half_trace ram pa walk hit)
    (HalfOk (ram_half ram pa) tc (scalar_coherent_half_cache ram ic pa hit)) /\
  bus_txns_step (ram_bus_step base size) (scalar_coherent_half_trace ram pa walk hit) ram ram /\
  icache_byte_matches_ram ram (scalar_coherent_half_cache ram ic pa hit).
Proof.
  intros Htranslation Hwalk Hrange [Hpmp Hpma] Hcoherent Hlookup.
  unfold scalar_coherent_half_trace, scalar_coherent_half_cache.
  destruct hit.
  - destruct (Hlookup eq_refl) as (halfword & Hcached).
    pose proof (icache_byte_matches_ram_implies_half _ _ Hcoherent _ _ Hcached) as Hhalf.
    split; [|now split].
    eapply FetchHalf_ICacheHit with (pa := pa); first [eassumption | now rewrite <- Hhalf].
  - split.
    + unfold ram_read_txn, ram_half.
      eapply FetchHalf_BusOk with (txns := walk) (pa := pa); eassumption.
    + split.
      * eapply bus_txns_step_append; [exact Hwalk |].
        cbn [ram_read_txn]. econstructor; [now apply Ram_Load | constructor].
      * now apply icache_insert_ram_half_preserves_bytes.
Qed.

(** The source may independently hit its coherent I-cache for either half
    of the word. The generated fetch still reads a single W4 at the aligned
    physical address and reaches the related direct translation cache. *)
Theorem scalar_sail_board_coherent_aligned_fetch32 ram_size hid h s rom ram
    pa tlb' walk lo_hit hi_hit :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let raw := ram_word32 ram pa in
  let high := bv_add_Z pa 2 in
  let ic0 := hart_icache h in
  let ic1 := scalar_coherent_half_cache ram ic0 pa lo_hit in
  let ic2 := scalar_coherent_half_cache ram ic1 high hi_hit in
  let trace1 := scalar_coherent_half_trace ram pa walk lo_hit in
  let trace2 := scalar_coherent_half_trace ram high [] hi_hit in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_extract 0 2 raw = Z_to_bv 2 3 ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) walk ram ram ->
  range_contains base size pa W4 = true ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  icache_byte_matches_ram ram ic0 ->
  (lo_hit = true -> exists halfword, icache_lookup_half ic0 pa = Some halfword) ->
  (hi_hit = true -> exists halfword, icache_lookup_half ic1 high = Some halfword) ->
  fetch_instr_direct cfg h (trace1 ++ trace2) (FetchOk 4 raw (decode32 raw) tlb' ic2) /\
  bus_txns_step (ram_bus_step base size) (trace1 ++ trace2) ram ram /\
  icache_byte_matches_ram ram ic2 /\
  exists fetched trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_Base raw) (fetched, mem) trace /\
    R_hart (set_tlb h tlb') fetched /\
    R_scalar_direct_translation_cache tlb' fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv base size mem raw high ic0 ic1 ic2 trace1 trace2 Hsize
    Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Halign Hraw Hlow Hwalk Hrange Hpmp
    Hcoherent Hhit1 Hhit2.
  assert (Hphysical : Z.rem (bv_unsigned pa) 4 = 0 /\
    translate_addr_direct cfg cs tlb' priv AccFetch (bv_add_Z pc 2) [] (TransOk high tlb')).
  { destruct (translation_active cs priv) eqn:Hactive.
    - exact (scalar_direct_fetch32_high_half cfg cs (hart_tlb h) priv pc walk pa tlb'
        Halign Hactive (scalar_cache_unique _ _ Hcache) Hlow).
    - inversion Hlow as [eff Hbare | | entry eff Htranslated | |
        pt_trace level pte eff Htranslated |]; subst walk pa tlb'.
      + split; [exact Halign | now apply TransDirect_Bare].
      + change (translation_active cs priv = true) in Htranslated. congruence.
      + change (translation_active cs priv = true) in Htranslated. congruence. }
  destruct Hphysical as [Halign_pa Hhigh].
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). lia. }
  assert (Hjsonpma : pma_check_access sail_rva20s64_platform pa W4 AccFetch false false <> None).
  { apply ScalarAccessFetchHalfPermissions.scalar_configured_fetch_ram_allow;
      [reflexivity | exact Hlo |].
    change (bv_unsigned pa + 4 <= 0x100000000). lia. }
  destruct (scalar_sail_board_fetch_word_permissions ram_size hid cs priv pa s
    Hsize Hvalid Hlo Hhi Hpmp Hjsonpma (scalar_board_sv39_pma _ Hcontrols))
    as (Hperm1 & Hperm2 & _).
  destruct (scalar_fetch_word_range_halves base size pa Hvalid Hrange) as [Hrange1 Hrange2].
  destruct (scalar_source_coherent_fetch_half cfg cs priv (hart_tlb h) tlb' ic0 ram base size
    pc pa walk lo_hit Hlow Hwalk Hrange1 Hperm1 Hcoherent Hhit1) as (Hsrc1 & Hbus1 & Hic1).
  destruct (scalar_source_coherent_fetch_half cfg cs priv tlb' tlb' ic1 ram base size
    (bv_add_Z pc 2) high [] hi_hit Hhigh ltac:(constructor) Hrange2 Hperm2 Hic1 Hhit2)
    as (Hsrc2 & Hbus2 & Hic2).
  split.
  { unfold raw, ram_word32. eapply Fetch_32Ok.
    - exact (ScalarAccessPagedFetch.scalar_fetch_aligned_bit0 pc Halign).
    - exact Hsrc1.
    - now apply ram_word32_not_compressed.
    - exact Hsrc2. }
  split; [eapply bus_txns_step_append; eassumption |].
  split; [exact Hic2 |].
  destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
  destruct (scalar_source_direct_translation_runs_sail board cfg h s rom ram AccFetch
    pc walk pa tlb' Hrel Hcache (scalar_paging_registers_from_hart h s priv Hrel Hpaging Hsatp)
    Sv39PermFetch (fun _ => Hukte) Hsse Hpbmt
    (scalar_sail_board_ram_pte_reads_paired ram_size hid cs pc s ram Hsize
      (R_hart_pmp _ _ Hrel) Hlegal Hpma Hhtif) Hlow Hwalk)
    as (fetched & tr & Htranslate & Hhart & Hfetched_cache & Hframe).
  assert (Hpma' : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) fetched =
      sail_rva20s64_pma_regions).
  { now rewrite Hframe by discriminate. }
  assert (Hhtif' : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) fetched =
      None).
  { now rewrite Hframe by discriminate. }
  destruct (scalar_sail_board_fetch_word_permissions ram_size hid cs priv pa fetched
    Hsize Hvalid Hlo Hhi Hpmp Hjsonpma Hpma') as (_ & _ & region & Hregion & Hexec).
  assert (Hclint : bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned pa + 4) by (change (34340864 < bv_unsigned pa + 4); lia).
  assert (Hsig : bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned pa + 4) by (change (201326624 < bv_unsigned pa + 4); lia).
  destruct (sail_scalar_ifetch4_from_permissions board cs fetched rom ram pa priv region
    Halign_pa Hrange (R_hart_pmp _ _ Hhart) Hlegal Hpmp Hregion Hexec Hhtif' Hclint Hsig)
    as [tread Hread].
  destruct (scalar_paged_fetch32_agrees translate_addr_direct board cfg h s fetched rom ram
    pa tlb' tlb' walk [] ST.PBMT_PMA tr tread (eq_sym (R_hart_pc _ _ Hrel))
    (R_hart_privilege _ _ Hrel) Halign Hraw Hlow Hhigh Hperm1 Hperm2 Hrange1 Hrange2
    Hwalk ltac:(constructor) Htranslate Hread) as (_ & _ & tbytes & tfetch & _ & Hfetch).
  exists fetched, tfetch. split; [exact Hfetch |]. split; [exact Hhart |].
  now split.
Qed.

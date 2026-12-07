(** * Coherent word-aligned RAM fetch under the exact runtime PMA table *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus BareFetch RamChunks FenceEquiv
  ICacheBoundary ScalarAccessPmpSubrange
  ScalarAccessPagedFetch ScalarAccessPagedFetchDirect ScalarAccessDirectTranslationCache
  PmpEquiv PCBridge ClockBridge MemComposition FetchWordAgreement Bitfield JumpAlignment RvcFetch RvcFetchPhysical2
  ScalarAccessTranslatedAlignment ScalarAccessFetchAlignedRvc ScalarAccessPmaRangeComposition
  Sv39EquivPmpScan ScalarFetchPma ScalarAccessBoardSourceFetchTotal
  ScalarAccessBoardExactPma ScalarAccessBoardCoherentAlignedFetch.


Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_exact_board_aligned_ram_ifetch4 ram_size cs s rom ram pa priv :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let high := bv_add_Z pa 2 in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pa) 4 = 0 ->
  range_contains base size pa W4 = true ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  range_contains base size pa W2 = true /\
  range_contains base size high W2 = true /\
  fetch_permission cfg cs priv pa /\
  fetch_permission cfg cs priv high /\
  exists trace,
    sail_run (sail_scalar_physical_effects board)
      (Sail.mem_read (ST.InstructionFetch tt) ST.PBMT_PMA (pmp_sail_priv priv)
        (ST.Physaddr pa) 4 false false false)
      (s, mem) (Values.Ok (ram_word32 ram pa)) (s, mem) trace.
Proof.
  intros board cfg base size mem high Hsize Hrel Hlegal Halign_pa Hrange Hpmp Htable Hhtif.
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). lia. }
  destruct (scalar_fetch_word_range_halves base size pa Hvalid Hrange) as [Hrange1 Hrange2].
  assert (Hbound : bv_unsigned pa + 4 < bv_modulus 64).
  { change (bv_unsigned pa + 4 < 18446744073709551616). lia. }
  destruct (pmp_fetch_word_allows_halves (csr_pmp cs) priv pa Hbound Hpmp) as [Hpmp1 Hpmp2].
  assert (Hperm1 : fetch_permission cfg cs priv pa).
  { split; [exact Hpmp1|].
    exact (proj2 (scalar_sail_board_fetch_pma_allows_iff_range ram_size 0 pa W2 Hsize) Hrange1). }
  assert (Hperm2 : fetch_permission cfg cs priv high).
  { split; [exact Hpmp2|].
    exact (proj2 (scalar_sail_board_fetch_pma_allows_iff_range ram_size 0 high W2 Hsize) Hrange2). }
  pose proof (proj1 (proj2 (scalar_exact_board_pma_tables_agree ram_size Hsize))) as Hregions.
  cbn beta zeta in Hregions.
  assert (Hsource_pma : pma_check_access cfg pa W4 AccFetch false false <> None).
  { exact (proj2 (scalar_sail_board_fetch_pma_allows_iff_range ram_size 0 pa W4 Hsize) Hrange). }
  destruct (sail_scalar_fetch4_pma_exec cfg _ pa Hregions Hvalid Hsource_pma)
    as (region & Hregion & Hexec).
  rewrite <- Htable in Hregion.
  assert (Hclint : bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned pa + 4) by (change (34340864 < bv_unsigned pa + 4); lia).
  assert (Hsig : bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned pa + 4) by (change (201326624 < bv_unsigned pa + 4); lia).
  destruct (sail_scalar_ifetch4_from_permissions board cs s rom ram pa priv region
    Halign_pa Hrange Hrel Hlegal Hpmp Hregion Hexec Hhtif Hclint Hsig)
    as [tread Hread].
  exact (conj Hrange1 (conj Hrange2 (conj Hperm1 (conj Hperm2 (ex_intro _ tread Hread))))).
Qed.

Theorem scalar_exact_board_coherent_aligned_fetch32 ram_size h s fetched rom ram
    pa tlb' walk lo_hit hi_hit ttranslate :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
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
  R_hart (set_tlb h tlb') fetched ->
  R_scalar_direct_translation_cache tlb' fetched ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) fetched =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) fetched = None ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_extract 0 2 raw = Z_to_bv 2 3 ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) walk ram ram ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (fetched, mem) ttranslate ->
  range_contains base size pa W4 = true ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  icache_byte_matches_ram ram ic0 ->
  (lo_hit = true -> exists halfword, icache_lookup_half ic0 pa = Some halfword) ->
  (hi_hit = true -> exists halfword, icache_lookup_half ic1 high = Some halfword) ->
  fetch_instr_direct cfg h (trace1 ++ trace2) (FetchOk 4 raw (decode32 raw) tlb' ic2) /\
  bus_txns_step (ram_bus_step base size) (trace1 ++ trace2) ram ram /\
  icache_byte_matches_ram ram ic2 /\
  exists trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_Base raw) (fetched, mem) trace /\
    R_hart (set_tlb h tlb') fetched /\
    R_scalar_direct_translation_cache tlb' fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv base size mem raw high ic0 ic1 ic2 trace1 trace2 Hsize
    Hrel Hcache Hhart Hfetched_cache Hframe Htable Hhtif Hlegal Halign Hraw
    Hlow Hwalk Htranslate Hrange Hpmp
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
  destruct (scalar_exact_board_aligned_ram_ifetch4 ram_size cs fetched rom ram pa priv
    Hsize (R_hart_pmp _ _ Hhart) Hlegal Halign_pa Hrange Hpmp Htable Hhtif)
    as (Hrange1 & Hrange2 & Hperm1 & Hperm2 & tread & Hread).
  destruct (ScalarAccessBoardCoherentAlignedFetch.scalar_source_coherent_fetch_half cfg cs priv (hart_tlb h) tlb' ic0 ram base size
    pc pa walk lo_hit Hlow Hwalk Hrange1 Hperm1 Hcoherent Hhit1) as (Hsrc1 & Hbus1 & Hic1).
  destruct (ScalarAccessBoardCoherentAlignedFetch.scalar_source_coherent_fetch_half cfg cs priv tlb' tlb' ic1 ram base size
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
  destruct (scalar_paged_fetch32_agrees translate_addr_direct board cfg h s fetched rom ram
    pa tlb' tlb' walk [] ST.PBMT_PMA ttranslate tread (eq_sym (R_hart_pc _ _ Hrel))
    (R_hart_privilege _ _ Hrel) Halign Hraw Hlow Hhigh Hperm1 Hperm2 Hrange1 Hrange2
    Hwalk ltac:(constructor) Htranslate Hread) as (_ & _ & tbytes & tfetch & _ & Hfetch).
  exists tfetch. split; [exact Hfetch |]. split; [exact Hhart |].
  now split.
Qed.

Theorem scalar_exact_board_coherent_aligned_rvc_fetch ram_size h s fetched rom ram
    pa tlb' walk hit ttranslate :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let lo := ram_half ram pa in
  let ic := scalar_coherent_half_cache ram (hart_icache h) pa hit in
  let txns := scalar_coherent_half_trace ram pa walk hit in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_hart (set_tlb h tlb') fetched ->
  R_scalar_direct_translation_cache tlb' fetched ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) fetched =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) fetched = None ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  sail_misa_c_enabled s ->
  is_compressed lo = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) walk ram ram ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (fetched, mem) ttranslate ->
  range_contains base size pa W4 = true ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  icache_byte_matches_ram ram (hart_icache h) ->
  (hit = true -> exists halfword, icache_lookup_half (hart_icache h) pa = Some halfword) ->
  fetch_instr_direct cfg h txns (FetchOk 2 (zext32 lo) (decode16 lo) tlb' ic) /\
  bus_txns_step (ram_bus_step base size) txns ram ram /\
  icache_byte_matches_ram ram ic /\
  exists trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_RVC lo) (fetched, mem) trace /\
    R_hart (set_tlb h tlb') fetched /\
    R_scalar_direct_translation_cache tlb' fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv base size mem lo ic txns Hsize Hrel Hhart Hcache Hframe
    Htable Hhtif Hlegal Halign HC Hcomp Hsource Hwalk Htranslate Hrange Hpmp Hcoherent Hhit.
  assert (Hvirt : is_aligned pc W4 = true).
  { unfold is_aligned. apply bool_decide_true.
    change (bv_unsigned pc mod 4 = 0).
    rewrite <- Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pc); lia).
    exact Halign. }
  assert (Hphys : Z.rem (bv_unsigned pa) 4 = 0).
  { apply (ScalarAccessTranslatedAlignment.scalar_is_aligned_remainder pa W4).
    eapply translate_addr_direct_success_preserves_alignment; eassumption. }
  destruct (scalar_exact_board_aligned_ram_ifetch4 ram_size cs fetched rom ram pa priv
    Hsize (R_hart_pmp _ _ Hhart) Hlegal Hphys Hrange Hpmp Htable Hhtif)
    as (Hrange_lo & _ & Hperm & _ & tread & Hread).
  destruct (ScalarAccessBoardCoherentAlignedFetch.scalar_source_coherent_fetch_half
    cfg cs priv (hart_tlb h) tlb' (hart_icache h) ram base size pc pa walk hit
    Hsource Hwalk Hrange_lo Hperm Hcoherent Hhit) as (Hhalf & Hbus & Hcache_bytes).
  split.
  { apply Fetch_Compressed; [exact (ScalarAccessPagedFetch.scalar_fetch_aligned_bit0 pc Halign)|exact Hhalf|exact Hcomp]. }
  split; [exact Hbus|]. split; [exact Hcache_bytes|].
  assert (Hp : ST.register_lookup sail_priv_reg s = pmp_sail_priv priv)
    by exact (R_hart_privilege _ _ Hrel).
  destruct (sail_scalar_fetch_bytes4_from_read board mem pc pc s fetched fetched
    (ST.Physaddr pa) ST.PBMT_PMA (ram_word32 ram pa) ttranslate tread
    ltac:(now rewrite Hp) ltac:(now rewrite Hp)) as (tbytes & Hbytes).
  assert (HC' : sail_misa_c_enabled fetched).
  { unfold sail_misa_c_enabled in *. now rewrite Hframe by discriminate. }
  assert (Hlow : bv_extract 0 2 lo <> Z_to_bv 2 3).
  { intro Hlow. unfold is_compressed in Hcomp. rewrite Hlow in Hcomp. discriminate. }
  destruct (sail_isRVC_rvc_runs reject_effects fetched lo HC' Hlow) as (tr & Hrvc_reg).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hrvc_reg) as Hrvc.
  assert (Hhalf_run : @subrange_vec_dec 32 (ram_word32 ram pa) 15 0 = lo).
  { rewrite sail_fetch_low16. unfold ram_word32, lo.
    rewrite (extract_concat_low 16 16), extract_all by lia. reflexivity. }
  assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
  destruct (sail_scalar_fetch_aligned_rvc_from_bytes board mem s fetched (ram_word32 ram pa) tbytes tr
    ltac:(now rewrite Hpc) ltac:(now rewrite Hhalf_run) ltac:(now rewrite Hpc)) as (trace & Hfetch).
  rewrite Hhalf_run in Hfetch. exists trace. exact (conj Hfetch (conj Hhart (conj Hcache Hframe))).
Qed.

(** * Coherent two-byte instruction fetch under the exact runtime PMA table *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv ClockBridge
  SailPhysicalBus SailScalarPhysicalBus BareFetch FenceEquiv ICacheBoundary PCBridge JumpAlignment
  RvcFetchPhysical2 ScalarAccessFetchRvc
  ScalarAccessBoardExactPma ScalarAccessBoardSourceFetchTotal ScalarFetchPma ScalarAccessFetchHalfPhysical
  ScalarAccessBoardCoherentAlignedFetch ScalarAccessDirectTranslationCache ScalarAccessTranslatedAlignment
  Sv39EquivPmpScan.

Open Scope Z_scope.

Lemma sail_scalar_exact_board_ram_ifetch2 ram_size cs s rom ram pa priv :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pa) 2 = 0 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W2 = true ->
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  fetch_permission cfg cs priv pa /\
  exists trace,
    sail_run (sail_scalar_physical_effects board)
      (Sail.mem_read (ST.InstructionFetch tt) ST.PBMT_PMA (pmp_sail_priv priv)
        (ST.Physaddr pa) 2 false false false)
      (s, mem) (Values.Ok (ram_half ram pa)) (s, mem) trace.
Proof.
  intros board cfg mem Hsize Hrel Hlegal Halign Hrange Hpmp Htable Hhtif.
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 2 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  pose proof (proj2 (scalar_sail_board_fetch_pma_allows_iff_range ram_size 0 pa W2 Hsize) Hrange)
    as Hsource_pma.
  split; [exact (conj Hpmp Hsource_pma)|].
  pose proof (proj1 (proj2 (scalar_exact_board_pma_tables_agree ram_size Hsize))) as Hregions.
  cbn beta zeta in Hregions.
  destruct (sail_scalar_fetch_pma_exec cfg _ pa 2 Hregions ltac:(lia)
    ltac:(change (bv_unsigned pa + 2 < 18446744073709551616); lia) Hsource_pma)
    as (region & Hregion & Hexec).
  rewrite <- Htable in Hregion.
  exact (sail_scalar_ifetch2_from_permissions board cs s rom ram pa priv region
    Halign Hrange Hrel Hlegal Hpmp Hregion Hexec Hhtif
    ltac:(change (34340864 < bv_unsigned pa + 2); lia)
    ltac:(change (201326624 < bv_unsigned pa + 2); lia)).
Qed.

Theorem scalar_exact_board_coherent_half_fetch ram_size h s fetched rom ram start va ic
    pa tlb' walk hit ttranslate :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let lo := ram_half ram pa in
  let ic' := scalar_coherent_half_cache ram ic pa hit in
  let txns := scalar_coherent_half_trace ram pa walk hit in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_hart (set_tlb h tlb') fetched ->
  R_scalar_direct_translation_cache tlb' fetched ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) fetched = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) fetched = None ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va W2 = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) walk ram ram ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.translateAddr (ST.Virtaddr va) (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (fetched, mem) ttranslate ->
  range_contains base size pa W2 = true ->
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
  icache_byte_matches_ram ram ic ->
  (hit = true -> exists halfword, icache_lookup_half ic pa = Some halfword) ->
  fetch_half_using translate_addr_direct cfg cs (hart_tlb h) ic priv va txns (HalfOk lo tlb' ic') /\
  bus_txns_step (ram_bus_step base size) txns ram ram /\
  icache_byte_matches_ram ram ic' /\
  exists trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch_bytes start va 2)
      (s, mem) (ST.FetchBytes_Success (width := 2) lo) (fetched, mem) trace /\
    R_hart (set_tlb h tlb') fetched /\
    R_scalar_direct_translation_cache tlb' fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg cs priv base size mem lo ic' txns Hsize Hrel Hhart Hcache Hframe
    Htable Hhtif Hlegal Halign Hsource Hwalk Htranslate Hrange Hpmp Hcoherent Hhit.
  assert (Hphys : Z.rem (bv_unsigned pa) 2 = 0).
  { apply (ScalarAccessTranslatedAlignment.scalar_is_aligned_remainder pa W2).
    eapply translate_addr_direct_success_preserves_alignment; eassumption. }
  destruct (sail_scalar_exact_board_ram_ifetch2 ram_size cs fetched rom ram pa priv
    Hsize (R_hart_pmp _ _ Hhart) Hlegal Hphys Hrange Hpmp Htable Hhtif)
    as (Hperm & tread & Hread).
  destruct (ScalarAccessBoardCoherentAlignedFetch.scalar_source_coherent_fetch_half
    cfg cs priv (hart_tlb h) tlb' ic ram base size va pa walk hit Hsource Hwalk Hrange Hperm Hcoherent Hhit)
    as (Hhalf & Hbus & Hcache_bytes).
  assert (Hpriv : ST.register_lookup sail_priv_reg s = pmp_sail_priv priv)
    by exact (R_hart_privilege _ _ Hrel).
  destruct (sail_scalar_fetch_bytes2_from_read board mem start va s fetched fetched
    (ST.Physaddr pa) ST.PBMT_PMA lo ttranslate tread
    ltac:(now rewrite Hpriv) ltac:(now rewrite Hpriv)) as (trace & Hfetch).
  split; [exact Hhalf|]. split; [exact Hbus|]. split; [exact Hcache_bytes|].
  exists trace. exact (conj Hfetch (conj Hhart (conj Hcache Hframe))).
Qed.

Theorem scalar_exact_board_coherent_halfword_rvc_fetch ram_size h s fetched rom ram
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
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) fetched = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) fetched = None ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  is_compressed lo = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) walk ram ram ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (fetched, mem) ttranslate ->
  range_contains base size pa W2 = true ->
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
  icache_byte_matches_ram ram (hart_icache h) ->
  (hit = true -> exists halfword, icache_lookup_half (hart_icache h) pa = Some halfword) ->
  fetch_instr_direct cfg h txns (FetchOk 2 (BitOps.zext32 lo) (decode16 lo) tlb' ic) /\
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
    Htable Hhtif Hlegal Hrem Hc Hcomp Hsource Hwalk Htranslate Hrange Hpmp Hcoherent Hhit.
  destruct (RvcFetchPhysical2.mod4_two_low_bits pc Hrem) as (Hrem2 & _).
  assert (Hnonnegative : 0 <= bv_unsigned pc) by apply bv_unsigned_in_range.
  assert (Hmod : bv_unsigned pc mod 2 = 0)
    by (rewrite <- Z.rem_mod_nonneg by lia; exact Hrem2).
  assert (Hbit : bv_bit pc 0 = false).
  { unfold bv_bit. change (Z.testbit (bv_unsigned pc) 0 = false).
    rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 1 0) by lia.
    change (2 ^ 1) with 2. now rewrite Hmod. }
  assert (Halign : is_aligned pc W2 = true) by (unfold is_aligned; now apply bool_decide_true).
  destruct (scalar_exact_board_coherent_half_fetch ram_size h s fetched rom ram pc pc (hart_icache h)
    pa tlb' walk hit ttranslate Hsize Hrel Hhart Hcache Hframe Htable Hhtif Hlegal Halign
    Hsource Hwalk Htranslate Hrange Hpmp Hcoherent Hhit)
    as (Hhalf & Hbus & Hcache_bytes & tread & Hfetch & _ & _ & _).
  split; [apply Fetch_Compressed; assumption|].
  split; [exact Hbus|]. split; [exact Hcache_bytes|].
  assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
  assert (Hc' : sail_misa_c_enabled fetched).
  { unfold sail_misa_c_enabled in *. now rewrite Hframe by discriminate. }
  assert (Hlo : bv_extract 0 2 lo <> Z_to_bv 2 3).
  { intro Hlow. unfold is_compressed in Hcomp. rewrite Hlow in Hcomp. discriminate. }
  destruct (sail_scalar_fetch_halfword_rvc board mem s fetched lo tread ltac:(now rewrite Hpc)
    Hc Hc' Hlo ltac:(now rewrite Hpc)) as (trace & Hrun).
  exists trace. exact (conj Hrun (conj Hhart (conj Hcache Hframe))).
Qed.

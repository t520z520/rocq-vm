(** * Execute permission in the corresponding source and Sail PMA tables *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge
  HartStateEquiv PmpEquiv BareFetch RamChunks
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessSailPma ScalarAccessPagedFetchDirect
  DirectTlbInvariant Sv39EquivPmpScan.
From RocqVMProofs.SailEquiv Require SailBareTranslate.

Import ListNotations.
Open Scope Z_scope.

(** Instruction fetch only uses the region boundaries and execute permission. *)
Record R_scalar_fetch_pma_region (region : PMARegion) (sail_region : ST.PMA_Region) : Prop := {
  scalar_fetch_pma_base : ST.PMA_Region_base sail_region = pma_base region;
  scalar_fetch_pma_size : bv_unsigned (ST.PMA_Region_size sail_region) = pma_size region;
  scalar_fetch_pma_nonwrapping : bv_unsigned (pma_base region) + pma_size region < 2 ^ 64;
  scalar_fetch_pma_executable :
    ST.PMA_executable (ST.PMA_Region_attributes sail_region) = pma_executable (pma_attrs region)
}.

Lemma scalar_fetch_pma_region_from_scalar region sail_region :
  R_scalar_pma_region region sail_region ->
  ST.PMA_executable (ST.PMA_Region_attributes sail_region) = pma_executable (pma_attrs region) ->
  R_scalar_fetch_pma_region region sail_region.
Proof. intros [Hbase Hsize Hwrap _] Hexec. now constructor. Qed.

Theorem sail_scalar_fetch_pma_lookup_agrees regions sail_regions (pa : paddr) width :
  Forall2 R_scalar_fetch_pma_region regions sail_regions ->
  0 <= width ->
  bv_unsigned pa + width < 2 ^ 64 ->
  match lookup_pma regions pa width,
        Sail.matching_pma_region sail_regions (ST.Physaddr pa) width with
  | Some attrs, Some selected =>
      ST.PMA_executable (ST.PMA_Region_attributes selected) = pma_executable attrs
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros Hregions Hwidth Haddr.
  unfold Sail.matching_pma_region. cbn [Sail.bits_of_physaddr].
  rewrite SailBareTranslate.zero_extend_64_id.
  rewrite ScalarAccessSailPma.scalar_pma_to_bits64 by (pose proof (bv_unsigned_in_range 64 pa); lia).
  induction Hregions as [|region selected regions sail_regions Hregion Hregions IH].
  - exact I.
  - destruct Hregion as [Hbase Hsize Hwrap Hexec].
    cbn [lookup_pma Sail.matching_pma_region_bits_range].
    rewrite (sail_pma_region_match_width pa region selected width
      Hbase Hsize Hwrap Hwidth Haddr).
    destruct (pma_region_contains region pa width); assumption.
Qed.

Theorem sail_scalar_fetch_pma_exec cfg sail_regions (pa : paddr) width :
  Forall2 R_scalar_fetch_pma_region (cfg_regions cfg) sail_regions ->
  0 <= width ->
  bv_unsigned pa + width < 2 ^ 64 ->
  pma_check_range cfg pa width AccFetch false false <> None ->
  exists region, Sail.matching_pma_region sail_regions (ST.Physaddr pa) width = Some region /\
    ST.PMA_executable (ST.PMA_Region_attributes region) = true.
Proof.
  intros Hregions Hwidth Haddr Hallow.
  pose proof (sail_scalar_fetch_pma_lookup_agrees (cfg_regions cfg) sail_regions pa width
    Hregions Hwidth Haddr) as Hlookup.
  unfold pma_check_range in Hallow.
  destruct (paddr_valid pa); cbn [negb] in Hallow;
    [|exfalso; apply Hallow; reflexivity].
  destruct (lookup_pma (cfg_regions cfg) pa width) as [attrs|] eqn:Hsource;
    [|exfalso; apply Hallow; reflexivity].
  destruct (pma_executable attrs) eqn:Hexec;
    [|exfalso; apply Hallow; reflexivity].
  destruct (Sail.matching_pma_region sail_regions (ST.Physaddr pa) width) as [region|];
    [|contradiction].
  exists region. split; [reflexivity | exact Hlookup].
Qed.

Corollary sail_scalar_fetch4_pma_exec cfg sail_regions (pa : paddr) :
  Forall2 R_scalar_fetch_pma_region (cfg_regions cfg) sail_regions ->
  paddr_valid pa = true ->
  pma_check_access cfg pa W4 AccFetch false false <> None ->
  exists region, Sail.matching_pma_region sail_regions (ST.Physaddr pa) 4 = Some region /\
    ST.PMA_executable (ST.PMA_Region_attributes region) = true.
Proof.
  intros Hregions Hvalid Hallow.
  unfold paddr_valid in Hvalid. apply bool_decide_eq_true_1 in Hvalid.
  change (bv_unsigned pa < 72057594037927936) in Hvalid.
  apply (sail_scalar_fetch_pma_exec cfg sail_regions pa 4 Hregions); [lia | |exact Hallow].
  change (bv_unsigned pa + 4 < 18446744073709551616). lia.
Qed.

(** The two halfword permissions remain explicit because earlier, narrower
    PMA regions may select different permissions for a halfword. *)
Theorem scalar_paged_fetch32_direct_from_low_related_pma bcfg cfg h s s' rom ram pa tlb' pte t_translate :
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let pa_hi := bv_add_Z pa 2 in
  let word := ram_word32 ram pa in
  let ic1 := icache_insert_half (hart_icache h) pa (ram_half ram pa) in
  let ic2 := icache_insert_half ic1 pa_hi (ram_half ram pa_hi) in
  let txns := (pte ++ [ram_read_txn ram RFetch (pa, W2)]) ++ [ram_read_txn ram RFetch (pa_hi, W2)] in
  R_hart h s ->
  R_pmp cs s' ->
  translation_active cs priv = true ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_extract 0 2 word = Z_to_bv 2 3 ->
  tlb_slot_unique (hart_tlb h) ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc pte (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) pte ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) t_translate ->
  paddr_valid pa = true ->
  range_contains base size pa W4 = true ->
  fetch_permission cfg cs priv pa ->
  fetch_permission cfg cs priv pa_hi ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  Forall2 R_scalar_fetch_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s') ->
  pma_check_access cfg pa W4 AccFetch false false <> None ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s' = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa + 4 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa + 4 ->
  fetch_instr_direct cfg h txns (FetchOk 4 word (decode32 word) tlb' ic2) /\
  bus_txns_step (ram_bus_step base size) txns ram ram /\
  exists bytes_trace fetch_trace,
    sail_run handle (Sail.fetch_bytes pc pc 4) (s, mem)
      (ST.FetchBytes_Success (width := 4) word) (s', mem) bytes_trace /\
    sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Base word) (s', mem) fetch_trace.
Proof.
  intros pc cs priv base size mem handle pa_hi word ic1 ic2 txns Hrel Hpmp Hactive Hpc Halignword
    Hunique Hlow Hptw Htranslate Hpa Hrange Hperm1 Hperm2 Hlegal Hallow Hregions Hexecute Hhtif Hclint Hsig.
  destruct (sail_scalar_fetch4_pma_exec cfg _ pa Hregions Hpa Hexecute) as (region & Hregion & Hexec).
  exact (scalar_paged_fetch32_direct_from_low bcfg cfg h s s' rom ram pa tlb' pte region t_translate
    Hrel Hpmp Hactive Hpc Halignword Hunique Hlow Hptw Htranslate Hpa Hrange Hperm1 Hperm2
    Hlegal Hallow Hregion Hexec Hhtif Hclint Hsig).
Qed.

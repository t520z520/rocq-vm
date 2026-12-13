(** * Two successful source translations on the exact board *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv FenceEquiv
  Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessSourceTranslation ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslation.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

(** The two RAM images allow an intervening operation to update memory while
    leaving the first translation's register state and TLB available. *)
Theorem scalar_exact_board_two_successful_walks h s rom ram_before ram_after
    access va_low va_high pa_low pa_high walk_low walk_high tlb_mid tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let access_sail := pmp_sail_access access in
  let eff := effective_priv cs priv access in
  let mem_before := mkSailPhysicalMemory rom ram_before in
  let mem_after := mkSailPhysicalMemory rom ram_after in
  let ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  sv39_permission_access access access_sail ->
  translate_addr_direct cfg cs (hart_tlb h) priv access va_low walk_low (TransOk pa_low tlb_mid) ->
  translate_addr_direct cfg cs tlb_mid priv access va_high walk_high (TransOk pa_high tlb') ->
  bus_txns_step ram_bus walk_low ram_before ram_before ->
  bus_txns_step ram_bus walk_high ram_after ram_after ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  (pmp_sail_priv eff = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists mid high ttrans_low ttrans_high,
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va_low) access_sail (pmp_sail_priv eff))
      (s, mem_before) (Values.Ok (ST.Physaddr pa_low, ST.PBMT_PMA, tt)) (mid, mem_before) ttrans_low /\
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va_high) access_sail (pmp_sail_priv eff))
      (mid, mem_after) (Values.Ok (ST.Physaddr pa_high, ST.PBMT_PMA, tt)) (high, mem_after) ttrans_high /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_low = walk_low /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_high = walk_high /\
    R_hart (set_tlb h tlb_mid) mid /\
    R_hart (set_tlb h tlb') high /\
    R_scalar_direct_translation_cache tlb_mid mid /\
    R_scalar_direct_translation_cache tlb' high /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r mid = ST.register_lookup r s) /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r high = ST.register_lookup r s).
Proof.
  intros cs priv access_sail eff mem_before mem_after ram_bus Haccess Hsrc_low Hsrc_high
    Hram_low Hram_high Hhart Hcache Hpaging Hsatp Hregions Hhtif Huser Hsse Hpbmt Hlegal.
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000)
    by (split; [reflexivity | apply Z.le_refl]).
  pose proof (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va_low s ram_before
    (scalar_exact_board_pte_pma_regions 0x80000000 0 s Hsize Hregions)
    (R_hart_pmp _ _ Hhart) Hlegal Hhtif) as Hreads_low.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h s rom ram_before access
    va_low walk_low pa_low tlb_mid Hhart Hcache Hprofile Haccess
    Huser Hsse Hpbmt Hreads_low Hsrc_low Hram_low)
    as (mid & ttrans_low & Htranslate_low & Htrace_low & Hmid & Hcache_mid & Hframe_mid).
  set (h_mid := set_tlb h tlb_mid).
  pose proof (scalar_paging_registers_from_hart h_mid mid eff Hmid Hpaging Hsatp) as Hprofile_mid.
  assert (Hregions_mid : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) mid =
    scalar_exact_board_pma_regions 0x80000000).
  { now rewrite Hframe_mid by discriminate. }
  assert (Hhtif_mid : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) mid = None).
  { now rewrite Hframe_mid by discriminate. }
  assert (Huser_mid : pmp_sail_priv eff = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) mid) =
      MachineWord.N_to_word 1 0).
  { intro Hpriv. rewrite Hframe_mid by discriminate. exact (Huser Hpriv). }
  assert (Hsse_mid : Sail._get_MEnvcfg_SSE
    (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) mid) = MachineWord.N_to_word 1 0).
  { now rewrite Hframe_mid by discriminate. }
  assert (Hpbmt_mid : Sail._get_MEnvcfg_PBMTE
    (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) mid) = MachineWord.N_to_word 1 0).
  { now rewrite Hframe_mid by discriminate. }
  pose proof (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va_high mid ram_after
    (scalar_exact_board_pte_pma_regions 0x80000000 0 mid Hsize Hregions_mid)
    (R_hart_pmp _ _ Hmid) Hlegal Hhtif_mid) as Hreads_high.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h_mid mid rom ram_after access
    va_high walk_high pa_high tlb' Hmid Hcache_mid Hprofile_mid Haccess
    Huser_mid Hsse_mid Hpbmt_mid Hreads_high Hsrc_high Hram_high)
    as (high & ttrans_high & Htranslate_high & Htrace_high & Hhigh & Hcache_high & Hframe_high).
  change (R_hart (set_tlb h tlb') high) in Hhigh.
  assert (Hframe : forall r, r <> sail_tlb_reg -> ST.register_lookup r high = ST.register_lookup r s).
  { intros r Hreg. now rewrite Hframe_high, Hframe_mid. }
  exists mid, high, ttrans_low, ttrans_high.
  exact (conj Htranslate_low (conj Htranslate_high (conj Htrace_low
    (conj Htrace_high (conj Hmid (conj Hhigh (conj Hcache_mid (conj Hcache_high
      (conj Hframe_mid Hframe))))))))).
Qed.

(** * A configured whole-word fetch grants both source halfword permissions *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From SailStdpp Require Import Values.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  BareFetch RamChunks SailPhysicalBus SailScalarPhysicalBus ScalarAccessPmpSubrange
  ScalarFetchPma DirectTlbInvariant Sv39EquivPmpScan.

Import ListNotations.

Open Scope Z_scope.

Local Lemma scalar_configured_pma_fetch cfg pa width :
  cfg_regions cfg = cfg_regions sail_rva20s64_platform ->
  pma_check_access cfg pa width AccFetch false false =
  if paddr_valid pa then
    if bool_decide (0x1000 <= bv_unsigned pa /\ bv_unsigned pa + width_bytes_Z width <= 0x2000)
    then None else if bool_decide (0x02000000 <= bv_unsigned pa /\ bv_unsigned pa + width_bytes_Z width <= 0x12000000)
    then None else if bool_decide (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + width_bytes_Z width <= 0x100000000)
    then Some pma_ram_attrs else None
  else None.
Proof.
  intro Hcfg. unfold pma_check_access, pma_check_range. rewrite Hcfg.
  destruct (paddr_valid pa); [|reflexivity].
  set (rom := bool_decide (0x1000 <= bv_unsigned pa /\ bv_unsigned pa + width_bytes_Z width <= 0x2000)).
  set (mmio := bool_decide (0x02000000 <= bv_unsigned pa /\ bv_unsigned pa + width_bytes_Z width <= 0x12000000)).
  set (ram := bool_decide (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + width_bytes_Z width <= 0x100000000)).
  change
    ((match (if rom then Some pma_rom_attrs else if mmio then Some pma_mmio_attrs
             else if ram then Some pma_ram_attrs else None) with
      | Some attrs => if pma_executable attrs then Some attrs else None
      | None => None
      end) = (if rom then None else if mmio then None else if ram then Some pma_ram_attrs else None)).
  destruct rom, mmio, ram; reflexivity.
Qed.

Local Lemma scalar_configured_fetch_ram_range cfg pa width :
  cfg_regions cfg = cfg_regions sail_rva20s64_platform ->
  pma_check_access cfg pa width AccFetch false false <> None ->
  0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + width_bytes_Z width <= 0x100000000.
Proof.
  intros Hcfg Hexec. rewrite scalar_configured_pma_fetch in Hexec by exact Hcfg.
  destruct (paddr_valid pa); [|exfalso; now apply Hexec].
  repeat match type of Hexec with
  | context [if ?c then _ else _] =>
      let Hselected := fresh "Hselected" in
      destruct c eqn:Hselected; try solve [exfalso; now apply Hexec]
  end.
  match goal with
  | H : bool_decide (0x80000000 <= bv_unsigned pa /\ _) = true |- _ =>
      exact (bool_decide_eq_true_1 _ H)
  end.
Qed.

Local Lemma scalar_configured_fetch_ram_allow cfg pa width :
  cfg_regions cfg = cfg_regions sail_rva20s64_platform ->
  0x80000000 <= bv_unsigned pa ->
  bv_unsigned pa + width_bytes_Z width <= 0x100000000 ->
  pma_check_access cfg pa width AccFetch false false <> None.
Proof.
  intros Hcfg Hlo Hhi. rewrite scalar_configured_pma_fetch by exact Hcfg.
  assert (Hwidth : 0 < width_bytes_Z width)
    by (destruct width; vm_compute; reflexivity).
  assert (Hv : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). lia. }
  assert (Hrom : bool_decide (0x1000 <= bv_unsigned pa /\
    bv_unsigned pa + width_bytes_Z width <= 0x2000) = false)
    by (apply bool_decide_false; lia).
  assert (Hmmio : bool_decide (0x02000000 <= bv_unsigned pa /\
    bv_unsigned pa + width_bytes_Z width <= 0x12000000) = false)
    by (apply bool_decide_false; lia).
  assert (Hram : bool_decide (0x80000000 <= bv_unsigned pa /\
    bv_unsigned pa + width_bytes_Z width <= 0x100000000) = true)
    by (apply bool_decide_true; auto).
  rewrite Hv, Hrom, Hmmio, Hram. discriminate.
Qed.

Theorem scalar_configured_fetch_word_allows_halves cfg cs priv (pa : paddr) :
  cfg_regions cfg = cfg_regions sail_rva20s64_platform ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  pma_check_access cfg pa W4 AccFetch false false <> None ->
  fetch_permission cfg cs priv pa /\ fetch_permission cfg cs priv (bv_add_Z pa 2).
Proof.
  intros Hcfg Hpmp Hpma.
  destruct (scalar_configured_fetch_ram_range cfg pa W4 Hcfg Hpma) as [Hlo Hhi].
  change (bv_unsigned pa + 4 <= 0x100000000) in Hhi.
  assert (Hbound : bv_unsigned pa + 4 < bv_modulus 64) by (change (bv_unsigned pa + 4 < 18446744073709551616); lia).
  assert (Hpa : bv_unsigned (bv_add_Z pa 2) = bv_unsigned pa + 2).
  { rewrite bv_add_Z_unsigned, bv_wrap_small; [reflexivity|].
    pose proof (bv_unsigned_in_range 64 pa). lia. }
  destruct (pmp_fetch_word_allows_halves (csr_pmp cs) priv pa Hbound Hpmp) as [Hleft Hright].
  split; unfold fetch_permission; split; try assumption.
  - apply scalar_configured_fetch_ram_allow; [exact Hcfg| lia |change (bv_unsigned pa + 2 <= 0x100000000); lia].
  - apply scalar_configured_fetch_ram_allow; [exact Hcfg|rewrite Hpa; lia|
      change (bv_unsigned (bv_add_Z pa 2) + 2 <= 0x100000000); rewrite Hpa; lia].
Qed.

Theorem scalar_configured_paged_fetch32_from_low bcfg cfg h s s' rom ram pa tlb' pte t_translate :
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
  cfg_regions cfg = cfg_regions sail_rva20s64_platform ->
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
  range_contains base size pa W4 = true ->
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
  intros pc cs priv base size mem handle pa_hi word ic1 ic2 txns Hcfg Hrel Hpmp Hactive Hpc
    Hword Hunique Hlow Hptw Htranslate Hrange Hlegal Hallow Hregions Hexecute Hhtif Hclint Hsig.
  assert (Hpa : paddr_valid pa = true).
  { unfold pma_check_access, pma_check_range in Hexecute.
    destruct (paddr_valid pa); [reflexivity | contradiction Hexecute; reflexivity]. }
  destruct (scalar_configured_fetch_word_allows_halves cfg cs priv pa Hcfg Hallow Hexecute)
    as [Hleft Hright].
  exact (scalar_paged_fetch32_direct_from_low_related_pma bcfg cfg h s s' rom ram pa tlb' pte t_translate
    Hrel Hpmp Hactive Hpc Hword Hunique Hlow Hptw Htranslate Hpa Hrange Hleft Hright
    Hlegal Hallow Hregions Hexecute Hhtif Hclint Hsig).
Qed.

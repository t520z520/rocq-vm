(** * A concrete W2 board fetch from a source translation and RAM trace *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge BareFetch RamChunks FenceEquiv
  ScalarAccessBoardTranslationProfile ScalarAccessSourceTranslation ScalarAccessBoardSourceWalk
  ScalarAccessBoardFetchPermissions ScalarAccessFetchHalfPermissions ScalarFetchPma
  ScalarAccessDirectTranslationCache ScalarAccessBootPma ScalarAccessFetchHalfPhysical
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan Sv39EquivWalkBody
  ScalarAccessTranslatedAlignment.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_half_fetch_from_source ram_size hid h s rom ram ic va pa tlb' walk :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let half := ram_half ram pa in
  let txns := walk ++ [ram_read_txn ram RFetch (pa, W2)] in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va W2 = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) walk ram ram ->
  range_contains base size pa W2 = true ->
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
  fetch_half_using translate_addr_direct cfg cs (hart_tlb h) ic priv va txns
    (HalfOk half tlb' (icache_insert_half ic pa half)) /\
  bus_txns_step (ram_bus_step base size) txns ram ram /\
  exists fetched trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch_bytes pc va 2)
      (s, mem) (ST.FetchBytes_Success (width := 2) half) (fetched, mem) trace /\
    R_hart (set_tlb h tlb') fetched /\
    R_scalar_direct_translation_cache tlb' fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv base size mem half txns Hsize Hrel Hcache Hpaging Hsatp
    [Hpma Hhtif Hukte Hsse Hpbmt] Hlegal Halign Hlow Hwalk Hrange Hpmp.
  assert (Hpa : Z.rem (bv_unsigned pa) 2 = 0).
  { apply (ScalarAccessTranslatedAlignment.scalar_is_aligned_remainder pa W2).
    eapply translate_addr_direct_success_preserves_alignment; eassumption. }
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 2 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). lia. }
  pose proof (ScalarAccessBoardFetchPermissions.scalar_board_ram_fetch_pma_allow
    ram_size hid pa 2 Hsize ltac:(lia) Hlo Hhi Hvalid) as Hboard_pma.
  assert (Hjson : pma_check_range sail_rva20s64_platform pa 2 AccFetch false false <> None).
  { apply (ScalarAccessFetchHalfPermissions.scalar_configured_fetch_ram_allow
      sail_rva20s64_platform pa W2); try reflexivity; [exact Hlo|].
    change (bv_unsigned pa + 2 <= 0x100000000). lia. }
  split.
  { unfold txns, half, ram_half, ram_read_txn.
    eapply FetchHalf_BusOk with (txns := walk) (pa := pa).
    - exact Hlow.
    - exact Hpmp.
    - change (pma_check_range cfg pa 2 AccFetch false false <> None).
      unfold cfg, board. rewrite Hboard_pma. discriminate. }
  split.
  { eapply bus_txns_step_append; [exact Hwalk|].
    cbn [ram_read_txn]. econstructor; [now apply Ram_Load|constructor]. }
  destruct (scalar_source_direct_translation_runs_sail board cfg h s rom ram AccFetch
    va walk pa tlb' Hrel Hcache (scalar_paging_registers_from_hart h s priv Hrel Hpaging Hsatp)
    Sv39PermFetch (fun _ => Hukte) Hsse Hpbmt
    (scalar_sail_board_ram_pte_reads_paired ram_size hid cs va s ram Hsize
      (R_hart_pmp _ _ Hrel) Hlegal Hpma Hhtif) Hlow Hwalk)
    as (fetched & tr & Htranslate & Hhart & Hfetched_cache & Hframe).
  destruct scalar_configured_pma_regions_agree as (_ & Hregions & _).
  destruct (sail_scalar_fetch_pma_exec sail_rva20s64_platform sail_rva20s64_pma_regions pa 2
    Hregions ltac:(lia) ltac:(change (bv_unsigned pa + 2 < 18446744073709551616); lia) Hjson)
    as (region & Hregion & Hexec).
  assert (Hselected : Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) fetched)
    (ST.Physaddr pa) 2 = Some region).
  { now rewrite Hframe, Hpma by discriminate. }
  assert (Hhtif_fetched : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) fetched = None).
  { now rewrite Hframe by discriminate. }
  destruct (sail_scalar_ifetch2_from_permissions board cs fetched rom ram pa priv region
    Hpa Hrange (R_hart_pmp _ _ Hhart) Hlegal Hpmp Hselected Hexec Hhtif_fetched
    ltac:(change (34340864 < bv_unsigned pa + 2); lia)
    ltac:(change (201326624 < bv_unsigned pa + 2); lia)) as (t_mem & Hread).
  assert (Hpriv : ST.register_lookup sail_priv_reg s = pmp_sail_priv priv).
  { rewrite (R_hart_privilege _ _ Hrel). unfold priv. now destruct (hart_priv h). }
  destruct (sail_scalar_fetch_bytes2_from_read board mem pc va s fetched fetched
    (ST.Physaddr pa) ST.PBMT_PMA half tr t_mem
    ltac:(rewrite Hpriv; exact Htranslate)
    ltac:(rewrite Hpriv; exact Hread)) as (trace & Hfetch).
  exists fetched, trace. split; [exact Hfetch|]. split; [exact Hhart|]. now split.
Qed.

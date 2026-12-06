(** * Constructing a source fetch and its exact RAM bus trace *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BareFetch RamChunks
  ScalarAccessBoardFetchPermissions ScalarAccessFetchHalfPermissions
  ScalarAccessSourceTranslationTotal
  ScalarAccessSourceRamTrace.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_lookup_pma_executable_region regions pa len attrs :
  lookup_pma regions pa len = Some attrs ->
  pma_executable attrs = true ->
  exists region, In region regions /\ pma_region_contains region pa len = true /\
    pma_executable (pma_attrs region) = true.
Proof.
  induction regions as [|region rest IH]; [discriminate|].
  cbn [lookup_pma]. destruct (pma_region_contains region pa len) eqn:Hrange.
  - intros [= <-] Hexec. exists region. split; [now left|now split].
  - intros Hlookup Hexec.
    destruct (IH Hlookup Hexec) as (found & Hin & Hfound & Hallowed).
    exists found. split; [now right|now split].
Qed.

(** The fixed board permits instruction fetch only in RAM. The byte range
    and address validity together also suffice for PMA approval. *)
Theorem scalar_sail_board_fetch_pma_allows_iff ram_size hid pa w :
  let board := sail_rva20s64_board_config ram_size in
  0 < ram_size <= 0x80000000 ->
  (pma_check_access (board_to_platform_cfg board hid) pa w AccFetch false false <> None <->
   paddr_valid pa = true /\ range_contains (vb_ram_base board) (vb_ram_size board) pa w = true).
Proof.
  intros board Hsize. split.
  - unfold pma_check_access, pma_check_range.
    destruct (paddr_valid pa) eqn:Hvalid; [cbn [negb]|intros H; exfalso; apply H; reflexivity].
    destruct (lookup_pma (cfg_regions (board_to_platform_cfg board hid))
      pa (width_bytes_Z w)) as [attrs|] eqn:Hlookup;
      [|intros Hdeny; exfalso; apply Hdeny; reflexivity].
    destruct (pma_executable attrs) eqn:Hexec;
      [|intros Hdeny; exfalso; apply Hdeny; reflexivity].
    intros _. split; [reflexivity|].
    destruct (scalar_lookup_pma_executable_region _ _ _ _ Hlookup Hexec)
      as (region & Hin & Hcontained & Hregion_exec).
    unfold board in Hin.
    cbn [board_to_platform_cfg cfg_regions sail_rva20s64_board_config vb_sail_profile app In] in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
      cbn [pma_attrs pma_executable pma_mmio_attrs pma_rom_attrs] in Hregion_exec;
      try discriminate Hregion_exec.
    change (pma_region_contains
      (mkPMARegion (Z_to_bv 64 0x80000000) ram_size pma_ram_attrs)
      pa (width_bytes_Z w) = true) in Hcontained.
    exact Hcontained.
  - intros [Hvalid Hrange]. unfold range_contains in Hrange.
    apply bool_decide_eq_true_1 in Hrange as [Hlo Hhi].
    assert (Hwidth : 0 < width_bytes_Z w) by (destruct w; reflexivity).
    intro Hdeny.
    assert (Hallow : pma_check_access (board_to_platform_cfg board hid)
      pa w AccFetch false false = Some pma_ram_attrs).
    { exact (ScalarAccessBoardFetchPermissions.scalar_board_ram_fetch_pma_allow
        ram_size hid pa (width_bytes_Z w) Hsize Hwidth Hlo Hhi Hvalid). }
    rewrite Hallow in Hdeny. discriminate.
Qed.

Corollary scalar_sail_board_fetch_pma_allows_iff_range ram_size hid pa w :
  let board := sail_rva20s64_board_config ram_size in
  0 < ram_size <= 0x80000000 ->
  (pma_check_access (board_to_platform_cfg board hid) pa w AccFetch false false <> None <->
   range_contains (vb_ram_base board) (vb_ram_size board) pa w = true).
Proof.
  intros board Hsize.
  unfold board.
  rewrite (scalar_sail_board_fetch_pma_allows_iff ram_size hid pa w Hsize).
  split; [intros [_ Hrange]; exact Hrange|].
  intro Hrange. split; [|exact Hrange].
  unfold range_contains in Hrange. apply bool_decide_eq_true_1 in Hrange as [_ Htop].
  change (bv_unsigned pa + width_bytes_Z w <= 0x80000000 + ram_size) in Htop.
  unfold paddr_valid. apply bool_decide_true.
  change (bv_unsigned pa < 72057594037927936).
  assert (Hwidth : 0 < width_bytes_Z w) by (destruct w; reflexivity).
  lia.
Qed.

(** The full RAM aperture reflects source fetch PMA denial to the JSON
    table for every native width. MMIO and ROM are nonexecutable in both. *)
Corollary scalar_full_sail_board_fetch_pma_denial_reflects hid pa w :
  pma_check_access (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) hid)
    pa w AccFetch false false = None ->
  pma_check_access sail_rva20s64_platform pa w AccFetch false false = None.
Proof.
  intro Hsource.
  destruct (pma_check_access sail_rva20s64_platform pa w AccFetch false false)
    as [attrs|] eqn:Hjson; [|reflexivity].
  pose proof (ScalarAccessFetchHalfPermissions.scalar_configured_fetch_ram_range
    sail_rva20s64_platform pa w eq_refl ltac:(congruence)) as Hbounds.
  assert (Hrange : range_contains 0x80000000 0x80000000 pa w = true).
  { unfold range_contains. apply bool_decide_true. exact Hbounds. }
  pose proof (proj2 (scalar_sail_board_fetch_pma_allows_iff_range
    0x80000000 hid pa w ltac:(lia)) Hrange) as Hallowed.
  contradiction.
Qed.

Lemma scalar_sail_board_source_fetch_half_total ram_size hid cs tlb ic priv va ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  0 < ram_size <= 0x80000000 ->
  exists txns result,
    fetch_half_using translate_addr_direct cfg cs tlb ic priv va txns result /\
    bus_txns_step bus txns ram ram /\
    Forall scalar_ram_load_store_success txns.
Proof.
  intros board cfg bus Hsize.
  destruct (scalar_sail_board_direct_translation_total ram_size hid cs tlb priv AccFetch va ram Hsize)
    as (walk & outcome & Htranslate & Hwalk & Hwalk_ok).
  destruct outcome as [pa tlb'|exc].
  2: { exists walk, (HalfFault exc va tlb).
       split; [now apply FetchHalf_TransFault|now split]. }
  destruct (pmp_check (csr_pmp cs) priv pa W2 AccFetch) eqn:Hpmp.
  2: { exists walk, (HalfFault ExcInstrAccessFault va tlb').
       split; [eapply FetchHalf_PmpPmaFault; [exact Htranslate|now left]|now split]. }
  destruct (pma_check_access cfg pa W2 AccFetch false false) as [attrs|] eqn:Hpma.
  2: { exists walk, (HalfFault ExcInstrAccessFault va tlb').
       split; [eapply FetchHalf_PmpPmaFault; [exact Htranslate|now right]|now split]. }
  assert (Hallowed : pma_check_access cfg pa W2 AccFetch false false <> None) by congruence.
  pose proof (proj2 (proj1 (scalar_sail_board_fetch_pma_allows_iff
    ram_size hid pa W2 Hsize) Hallowed)) as Hrange.
  set (lo := ram_half ram pa).
  exists (walk ++ [ram_read_txn ram RFetch (pa, W2)]),
    (HalfOk lo tlb' (icache_insert_half ic pa lo)).
  split.
  - unfold lo, ram_half, ram_read_txn.
    eapply FetchHalf_BusOk with (txns := walk) (pa := pa); eassumption.
  - split.
    + eapply bus_txns_step_append; [exact Hwalk|].
      unfold ram_read_txn. econstructor; [now apply Ram_Load|constructor].
    + apply Forall_app. split; [exact Hwalk_ok|].
      constructor; [apply scalar_ram_read_txn_success|constructor].
Qed.

(** Always choose the source bus constructor for an allowed halfword. This
    makes the witness usable after a silent I-cache eviction, while allowing
    the high half to use the TLB left by the low half. *)
Theorem scalar_sail_board_source_fetch_total ram_size hid h ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  0 < ram_size <= 0x80000000 ->
  exists txns result,
    fetch_instr_direct cfg h txns result /\
    bus_txns_step bus txns ram ram /\
    Forall scalar_ram_load_store_success txns.
Proof.
  intros board cfg bus Hsize.
  destruct (bv_bit (hart_pc h) 0) eqn:Halign.
  { exists [], (FetchFault ExcInstrAddrMisaligned (hart_pc h) (hart_tlb h)).
    split; [now apply Fetch_Misaligned|]. split; constructor. }
  destruct (scalar_sail_board_source_fetch_half_total ram_size hid (hart_csr h)
    (hart_tlb h) (hart_icache h) (hart_priv h) (hart_pc h) ram Hsize)
    as (low_txns & low & Hlow & Hlow_bus & Hlow_ok).
  destruct low as [lo tlb1 ic1|exc va tlb1].
  2: { exists low_txns, (FetchFault exc va tlb1).
       split; [now apply Fetch_LoFault|now split]. }
  destruct (is_compressed lo) eqn:Hcompressed.
  { exists low_txns, (FetchOk 2 (BitOps.zext32 lo) (decode16 lo) tlb1 ic1).
    split; [now apply Fetch_Compressed|now split]. }
  destruct (scalar_sail_board_source_fetch_half_total ram_size hid (hart_csr h)
    tlb1 ic1 (hart_priv h) (bv_add_Z (hart_pc h) 2) ram Hsize)
    as (high_txns & high & Hhigh & Hhigh_bus & Hhigh_ok).
  assert (Hbus : bus_txns_step bus (low_txns ++ high_txns) ram ram)
    by (eapply bus_txns_step_append; eassumption).
  assert (Hsuccess : Forall scalar_ram_load_store_success (low_txns ++ high_txns))
    by (apply Forall_app; now split).
  destruct high as [hi tlb2 ic2|exc va tlb2].
  - set (raw := bv_concat 32 hi lo).
    exists (low_txns ++ high_txns), (FetchOk 4 raw (decode32 raw) tlb2 ic2).
    split; [eapply Fetch_32Ok; eassumption|now split].
  - exists (low_txns ++ high_txns), (FetchFault exc va tlb2).
    split; [eapply Fetch_HiFault; eassumption|now split].
Qed.

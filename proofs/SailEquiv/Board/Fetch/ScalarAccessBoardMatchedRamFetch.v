(** * Matched RAM fetch at any even source PC with a coherent I-cache *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge FenceEquiv
  BareFetch RamChunks Bitfield ICacheBoundary JumpAlignment
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ScalarAccessBoardCoherentAlignedFetch ScalarAccessBoardCoherentRvcAnyEven
  ScalarAccessFetchAlignedRvc ScalarAccessFetchRvc
  ScalarAccessBoardSplitFetch RvcFetchBaseHalfwordPC ScalarAccessSourceRamTrace.

Import ListNotations.
Open Scope Z_scope.

(** The low RAM halfword chooses the instruction length. For a base
    instruction starting at PC mod 4 = 2, the high half can be translated
    separately with the cache left by the low half. *)
Theorem scalar_sail_board_coherent_ram_fetch_callback ram_size hid h rom ram pa tlb' walk :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let bus := ram_bus_step base size in
  let mem := mkSailPhysicalMemory rom ram in
  let lo := ram_half ram pa in
  0 < ram_size <= 0x80000000 ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  is_aligned pc W2 = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  (Z.rem (bv_unsigned pc) 4 = 0 ->
    range_contains base size pa W4 = true /\ pmp_check (csr_pmp cs) priv pa W4 AccFetch = true) ->
  (Z.rem (bv_unsigned pc) 4 = 2 ->
    range_contains base size pa W2 = true /\ pmp_check (csr_pmp cs) priv pa W2 AccFetch = true) ->
  (Z.rem (bv_unsigned pc) 4 = 2 -> is_compressed lo = false ->
    exists high_pa high_tlb high_walk,
      translate_addr_direct cfg cs tlb' priv AccFetch (bv_add_Z pc 2)
        high_walk (TransOk high_pa high_tlb) /\
      bus_txns_step bus high_walk ram ram /\
      range_contains base size high_pa W2 = true /\
      pmp_check (csr_pmp cs) priv high_pa W2 AccFetch = true) ->
  exists len raw decoded final_tlb ic txns result,
    ((is_compressed lo = true /\ len = 2 /\ raw = BitOps.zext32 lo /\
        decoded = decode16 lo /\ result = ST.F_RVC lo) \/
     (is_compressed lo = false /\ len = 4 /\
        decoded = decode32 raw /\ result = ST.F_Base raw)) /\
    (forall s,
      R_hart h s ->
      R_scalar_direct_translation_cache (hart_tlb h) s ->
      scalar_board_sv39_controls s ->
      sail_misa_c_enabled s ->
      fetch_instr_direct cfg h txns (FetchOk len raw decoded final_tlb ic) /\
      bus_txns_step bus txns ram ram /\
      exists fetched trace,
        sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
          (s, mem) result (fetched, mem) trace /\
        R_hart (set_tlb h final_tlb) fetched /\
        R_scalar_direct_translation_cache final_tlb fetched /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s)) /\
    Forall scalar_ram_load_store_success txns.
Proof.
  intros board cfg pc cs priv base size bus mem lo Hsize Hpaging Hsatp
    Hlegal Hcache_ram Halign Htrans Hwalk Hword Hhalf Hhigh.
  pose proof (scalar_direct_success_translation_load_store_trace _ _ _ _ _ _ _ _ _ Htrans)
    as Hwalk_success.
  destruct (ScalarAccessBoardCoherentRvcAnyEven.scalar_pc_half_aligned_rem4_cases pc Halign)
    as [Hrem | Hrem]; destruct (is_compressed lo) eqn:Hcompressed.
  - destruct (Hword Hrem) as [Hrange Hpmp].
    do 7 eexists. split; [left; repeat split|]. split.
    { intros s Hrel Hcache Hcontrols HC.
      destruct (scalar_sail_board_aligned_rvc_fetch_from_source
        ram_size hid h s rom ram pa tlb' walk Hsize Hrel Hcache Hpaging Hsatp Hcontrols
        Hlegal Hrem HC Hcompressed Htrans Hwalk Hrange Hpmp)
        as (Hsource & Hbus & fetched & trace & Hsail & Hhart & Htlb & Hframe).
      exact (conj Hsource (conj Hbus (ex_intro _ fetched (ex_intro _ trace
        (conj Hsail (conj Hhart (conj Htlb Hframe))))))). }
    apply Forall_app. split; [exact Hwalk_success|].
    constructor; [apply scalar_ram_read_txn_success|constructor].
  - destruct (Hword Hrem) as [Hrange Hpmp].
    assert (Hlowbits : bv_extract 0 2 (ram_word32 ram pa) = Z_to_bv 2 3).
    { unfold ram_word32. rewrite (extract_concat_low 16 16) by lia.
      now apply RvcFetchBaseHalfwordPC.ram_half_not_compressed_low2. }
    do 7 eexists. split; [right; repeat split|]. split.
    { intros s Hrel Hcache Hcontrols HC.
      destruct (scalar_sail_board_coherent_aligned_fetch32 ram_size hid h s rom ram pa tlb' walk
        false false Hsize Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Hrem Hlowbits Htrans
        Hwalk Hrange Hpmp Hcache_ram ltac:(discriminate) ltac:(discriminate))
        as (Hsource & Hbus & _ & fetched & trace & Hsail & Hhart & Htlb & Hframe).
      exact (conj Hsource (conj Hbus (ex_intro _ fetched (ex_intro _ trace
        (conj Hsail (conj Hhart (conj Htlb Hframe))))))). }
    change (Forall scalar_ram_load_store_success
      ((walk ++ [ram_read_txn ram RFetch (pa, W2)]) ++
      [ram_read_txn ram RFetch (bv_add_Z pa 2, W2)])).
    apply Forall_app. split.
    + apply Forall_app. split; [exact Hwalk_success|].
      constructor; [apply scalar_ram_read_txn_success|constructor].
    + constructor; [apply scalar_ram_read_txn_success|constructor].
  - destruct (Hhalf Hrem) as [Hrange Hpmp].
    do 7 eexists. split; [left; repeat split|]. split.
    { intros s Hrel Hcache Hcontrols HC.
      destruct (scalar_sail_board_rvc_fetch_from_source
        ram_size hid h s rom ram pa tlb' walk Hsize Hrel Hcache Hpaging Hsatp Hcontrols
        Hlegal Hrem HC Hcompressed Htrans Hwalk Hrange Hpmp)
        as (Hsource & Hbus & fetched & trace & Hsail & Hhart & Htlb & Hframe).
      exact (conj Hsource (conj Hbus (ex_intro _ fetched (ex_intro _ trace
        (conj Hsail (conj Hhart (conj Htlb Hframe))))))). }
    apply Forall_app. split; [exact Hwalk_success|].
    constructor; [apply scalar_ram_read_txn_success|constructor].
  - destruct (Hhalf Hrem) as [Hrange Hpmp].
    destruct (Hhigh Hrem eq_refl) as
      (high_pa & high_tlb & high_walk & Hhigh_trans & Hhigh_bus & Hhigh_range & Hhigh_pmp).
    do 7 eexists. split; [right; repeat split|]. split.
    { intros s Hrel Hcache Hcontrols HC.
      destruct (scalar_sail_board_split_fetch_from_source ram_size hid h s rom ram
        pa high_pa tlb' high_tlb walk high_walk Hsize Hrel Hcache Hpaging Hsatp Hcontrols Hlegal
        Hrem HC Hcompressed Htrans Hhigh_trans Hwalk Hhigh_bus Hrange Hhigh_range Hpmp Hhigh_pmp)
        as (Hsource & Hbus & fetched & trace & Hsail & Hhart & Htlb & Hframe).
      exact (conj Hsource (conj Hbus (ex_intro _ fetched (ex_intro _ trace
        (conj Hsail (conj Hhart (conj Htlb Hframe))))))). }
    apply Forall_app. split.
    + apply Forall_app. split; [exact Hwalk_success|].
      constructor; [apply scalar_ram_read_txn_success|constructor].
    + apply Forall_app. split.
      * eapply scalar_direct_success_translation_load_store_trace; exact Hhigh_trans.
      * constructor; [apply scalar_ram_read_txn_success|constructor].
Qed.

Theorem scalar_sail_board_matched_ram_fetch_callback ram_size hid h rom ram pa tlb' walk :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let bus := ram_bus_step base size in
  let mem := mkSailPhysicalMemory rom ram in
  let lo := ram_half ram pa in
  0 < ram_size <= 0x80000000 ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  hart_icache h = ∅ ->
  is_aligned pc W2 = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  (Z.rem (bv_unsigned pc) 4 = 0 ->
    range_contains base size pa W4 = true /\ pmp_check (csr_pmp cs) priv pa W4 AccFetch = true) ->
  (Z.rem (bv_unsigned pc) 4 = 2 ->
    range_contains base size pa W2 = true /\ pmp_check (csr_pmp cs) priv pa W2 AccFetch = true) ->
  (Z.rem (bv_unsigned pc) 4 = 2 -> is_compressed lo = false ->
    exists high_pa high_tlb high_walk,
      translate_addr_direct cfg cs tlb' priv AccFetch (bv_add_Z pc 2)
        high_walk (TransOk high_pa high_tlb) /\
      bus_txns_step bus high_walk ram ram /\
      range_contains base size high_pa W2 = true /\
      pmp_check (csr_pmp cs) priv high_pa W2 AccFetch = true) ->
  exists len raw decoded final_tlb ic txns result,
    ((is_compressed lo = true /\ len = 2 /\ raw = BitOps.zext32 lo /\
        decoded = decode16 lo /\ result = ST.F_RVC lo) \/
     (is_compressed lo = false /\ len = 4 /\
        decoded = decode32 raw /\ result = ST.F_Base raw)) /\
    (forall s,
      R_hart h s ->
      R_scalar_direct_translation_cache (hart_tlb h) s ->
      scalar_board_sv39_controls s ->
      sail_misa_c_enabled s ->
      fetch_instr_direct cfg h txns (FetchOk len raw decoded final_tlb ic) /\
      bus_txns_step bus txns ram ram /\
      exists fetched trace,
        sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
          (s, mem) result (fetched, mem) trace /\
        R_hart (set_tlb h final_tlb) fetched /\
        R_scalar_direct_translation_cache final_tlb fetched /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s)) /\
    Forall scalar_ram_load_store_success txns.
Proof.
  intros board cfg pc cs priv base size bus mem lo Hsize Hpaging Hsatp
    Hlegal Hempty Halign Htrans Hwalk Hword Hhalf Hhigh.
  assert (Hcoherent : icache_byte_matches_ram ram (hart_icache h)).
  { now rewrite Hempty; apply icache_byte_matches_ram_empty. }
  exact (scalar_sail_board_coherent_ram_fetch_callback ram_size hid h rom ram pa tlb' walk
    Hsize Hpaging Hsatp Hlegal Hcoherent Halign Htrans Hwalk Hword Hhalf Hhigh).
Qed.

Theorem scalar_sail_board_matched_ram_fetch ram_size hid h s rom ram pa tlb' walk :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let bus := ram_bus_step base size in
  let mem := mkSailPhysicalMemory rom ram in
  let lo := ram_half ram pa in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  hart_icache h = ∅ ->
  is_aligned pc W2 = true ->
  sail_misa_c_enabled s ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  (Z.rem (bv_unsigned pc) 4 = 0 ->
    range_contains base size pa W4 = true /\ pmp_check (csr_pmp cs) priv pa W4 AccFetch = true) ->
  (Z.rem (bv_unsigned pc) 4 = 2 ->
    range_contains base size pa W2 = true /\ pmp_check (csr_pmp cs) priv pa W2 AccFetch = true) ->
  (Z.rem (bv_unsigned pc) 4 = 2 -> is_compressed lo = false ->
    exists high_pa high_tlb high_walk,
      translate_addr_direct cfg cs tlb' priv AccFetch (bv_add_Z pc 2)
        high_walk (TransOk high_pa high_tlb) /\
      bus_txns_step bus high_walk ram ram /\
      range_contains base size high_pa W2 = true /\
      pmp_check (csr_pmp cs) priv high_pa W2 AccFetch = true) ->
  exists len raw decoded final_tlb ic txns result fetched trace,
    ((is_compressed lo = true /\ len = 2 /\ raw = BitOps.zext32 lo /\
        decoded = decode16 lo /\ result = ST.F_RVC lo) \/
     (is_compressed lo = false /\ len = 4 /\
        decoded = decode32 raw /\ result = ST.F_Base raw)) /\
    fetch_instr_direct cfg h txns (FetchOk len raw decoded final_tlb ic) /\
    bus_txns_step bus txns ram ram /\
    Forall scalar_ram_load_store_success txns /\
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) result (fetched, mem) trace /\
    R_hart (set_tlb h final_tlb) fetched /\
    R_scalar_direct_translation_cache final_tlb fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv base size bus mem lo Hsize Hrel Hcache Hpaging Hsatp
    Hcontrols Hlegal Hempty Halign HC Htrans Hwalk Hword Hhalf Hhigh.
  destruct (scalar_sail_board_matched_ram_fetch_callback ram_size hid h rom ram pa tlb' walk
    Hsize Hpaging Hsatp Hlegal Hempty Halign Htrans Hwalk Hword Hhalf Hhigh)
    as (len & raw & decoded & final_tlb & ic & txns & result & Hshape & Hfetch & Htrace).
  destruct (Hfetch s Hrel Hcache Hcontrols HC)
    as (Hsource & Hbus & fetched & trace & Hsail & Hhart & Hcache' & Hframe).
  exists len, raw, decoded, final_tlb, ic, txns, result, fetched, trace.
  exact (conj Hshape (conj Hsource (conj Hbus (conj Htrace
    (conj Hsail (conj Hhart (conj Hcache' Hframe))))))).
Qed.

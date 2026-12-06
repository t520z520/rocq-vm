(** * Coherent halfword fetch by either I-cache hit or RAM fallback *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  SailPhysicalBus BareFetch RamChunks FenceEquiv ScalarAccessBoardCoherentRvcFetch
  SailScalarPhysicalBus
  ScalarAccessFetchRvc ScalarAccessFetchAlignedRvc ScalarAccessDirectTranslationCache
  ScalarAccessBoardTranslationProfile ScalarPagingProfilePreservation
  SatpModePreservation Sv39EquivPmpScan RvcDecode JumpAlignment ICacheBoundary.

Import ListNotations.
Open Scope Z_scope.

(** The coherent cache determines a unique halfword at [pa].  If that
    halfword is present, fetch is served without a RAM read and retains the
    cache.  If absent, the ordinary board halfword path reads RAM and inserts
    those same bytes. *)
Theorem scalar_sail_board_coherent_rvc_fetch_choice ram_size hid h s rom ram pa tlb' walk lo :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let ic := hart_icache h in
  let lo_ram := ram_half ram pa in
  let txns := walk ++ [ram_read_txn ram RFetch (pa, W2)] in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  is_compressed lo = true ->
  lo = lo_ram ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) walk ram ram ->
  range_contains base size pa W2 = true ->
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
  icache_byte_matches_ram ram ic ->
  (fetch_instr_direct cfg h walk
     (FetchOk 2 (BitOps.zext32 lo) (decode16 lo) tlb' ic) /\
   bus_txns_step (ram_bus_step base size) walk ram ram /\
   icache_byte_matches_ram ram ic /\
   exists fetched trace,
     sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
       (s, mem) (ST.F_RVC lo) (fetched, mem) trace /\
     R_hart (set_tlb h tlb') fetched /\
     R_scalar_direct_translation_cache tlb' fetched /\
     forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s) \/
  (fetch_instr_direct cfg h txns
     (FetchOk 2 (BitOps.zext32 lo) (decode16 lo) tlb' (icache_insert_half ic pa lo)) /\
   bus_txns_step (ram_bus_step base size) txns ram ram /\
   icache_byte_matches_ram ram (icache_insert_half ic pa lo) /\
   exists fetched trace,
     sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
       (s, mem) (ST.F_RVC lo) (fetched, mem) trace /\
     R_hart (set_tlb h tlb') fetched /\
     R_scalar_direct_translation_cache tlb' fetched /\
     forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv base size mem ic lo_ram txns Hsize Hrel Hcache
    Hpaging Hsatp Hcontrols Hlegal Hrem Hc Hcomp Hlo Htranslate Hwalk Hrange Hpmp Hcoherent.
  pose proof (icache_byte_matches_ram_implies_half _ _ Hcoherent) as Hhalf_coherent.
  destruct (icache_lookup_half ic pa) as [hit|] eqn:Hhit.
  - assert (Hhit_ram : hit = lo).
    { rewrite Hlo. exact (Hhalf_coherent pa hit Hhit). }
    subst hit.
    destruct (scalar_sail_board_rvc_fetch_from_coherent_hit
      ram_size hid h s rom ram pa tlb' walk lo Hsize Hrel Hcache Hpaging Hsatp
      Hcontrols Hlegal Hrem Hc Hcomp Htranslate Hwalk Hrange Hpmp Hcoherent Hhit)
      as [Hfetch (fetched & trace & Hrun & Hhart & Hcache' & Hframe)].
    left. split; [exact Hfetch|]. split; [exact Hwalk|].
    split; [exact Hcoherent|]. exists fetched, trace. auto.
  - right. rewrite Hlo in Hcomp. rewrite Hlo.
    destruct (scalar_sail_board_rvc_fetch_from_source
      ram_size hid h s rom ram pa tlb' walk Hsize Hrel Hcache Hpaging Hsatp
      Hcontrols Hlegal Hrem Hc Hcomp Htranslate Hwalk Hrange Hpmp)
      as [Hfetch [Hbus Hrun]].
    split; [exact Hfetch|]. split; [exact Hbus|].
    split; [now apply icache_insert_ram_half_preserves_bytes|]. exact Hrun.
Qed.

(** The word-aligned halfword case has a W4 permission envelope.  A RAM
    fallback still performs the single W2 read needed to decode C.NOP and
    other compressed instructions. *)
Theorem scalar_sail_board_aligned_coherent_rvc_fetch_choice ram_size hid h s rom ram pa tlb' walk lo :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let ic := hart_icache h in
  let lo_ram := ram_half ram pa in
  let txns := walk ++ [ram_read_txn ram RFetch (pa, W2)] in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  sail_misa_c_enabled s ->
  is_compressed lo = true ->
  lo = lo_ram ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) walk ram ram ->
  range_contains base size pa W4 = true ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  icache_byte_matches_ram ram ic ->
  (fetch_instr_direct cfg h walk
     (FetchOk 2 (BitOps.zext32 lo) (decode16 lo) tlb' ic) /\
   bus_txns_step (ram_bus_step base size) walk ram ram /\
   icache_byte_matches_ram ram ic /\
   exists fetched trace,
     sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
       (s, mem) (ST.F_RVC lo) (fetched, mem) trace /\
     R_hart (set_tlb h tlb') fetched /\
     R_scalar_direct_translation_cache tlb' fetched /\
     forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s) \/
  (fetch_instr_direct cfg h txns
     (FetchOk 2 (BitOps.zext32 lo) (decode16 lo) tlb' (icache_insert_half ic pa lo)) /\
   bus_txns_step (ram_bus_step base size) txns ram ram /\
   icache_byte_matches_ram ram (icache_insert_half ic pa lo) /\
   exists fetched trace,
     sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
       (s, mem) (ST.F_RVC lo) (fetched, mem) trace /\
     R_hart (set_tlb h tlb') fetched /\
     R_scalar_direct_translation_cache tlb' fetched /\
     forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv base size mem ic lo_ram txns Hsize Hrel Hcache
    Hpaging Hsatp Hcontrols Hlegal Halign Hc Hcomp Hlo Htranslate Hwalk Hrange Hpmp Hcoherent.
  pose proof (icache_byte_matches_ram_implies_half _ _ Hcoherent) as Hhalf_coherent.
  destruct (icache_lookup_half ic pa) as [hit|] eqn:Hhit.
  - assert (Hhit_ram : hit = lo).
    { rewrite Hlo. exact (Hhalf_coherent pa hit Hhit). }
    subst hit.
    destruct (scalar_sail_board_aligned_rvc_fetch_from_coherent_hit
      ram_size hid h s rom ram pa tlb' walk lo Hsize Hrel Hcache Hpaging Hsatp
      Hcontrols Hlegal Halign Hc Hcomp Htranslate Hwalk Hrange Hpmp Hcoherent Hhit)
      as [Hfetch (fetched & trace & Hrun & Hhart & Hcache' & Hframe)].
    left. split; [exact Hfetch|]. split; [exact Hwalk|].
    split; [exact Hcoherent|]. exists fetched, trace. auto.
  - right. rewrite Hlo in Hcomp. rewrite Hlo.
    destruct (scalar_sail_board_aligned_rvc_fetch_from_source
      ram_size hid h s rom ram pa tlb' walk Hsize Hrel Hcache Hpaging Hsatp
      Hcontrols Hlegal Halign Hc Hcomp Htranslate Hwalk Hrange Hpmp)
      as [Hfetch [Hbus Hrun]].
    split; [exact Hfetch|]. split; [exact Hbus|].
    split; [now apply icache_insert_ram_half_preserves_bytes|]. exact Hrun.
Qed.

(** * A split instruction fetch with independent coherent I-cache choices *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus PCBridge BareFetch RamChunks FenceEquiv
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessBoardHalfFetchFromSource ScalarAccessHalfwordFetch ScalarAccessGeometry
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan JumpAlignment
  RvcFetchBaseHalfwordPC ICacheBoundary ScalarAccessBoardCoherentHalfFetch
  ScalarAccessBoardSplitFetch.

Import ListNotations.
Open Scope Z_scope.

Local Definition half_cache_after ram ic pa (hit : bool) :=
  if hit then ic else icache_insert_half ic pa (ram_half ram pa).

Local Definition half_source_trace ram pa walk (hit : bool) :=
  if hit then walk else walk ++ [ram_read_txn ram RFetch (pa, W2)].

Local Lemma scalar_sail_board_coherent_half_choice ram_size hid h s rom ram ic va pa tlb' walk hit :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let mem := mkSailPhysicalMemory rom ram in
  let half := ram_half ram pa in
  let next := half_cache_after ram ic pa hit in
  let txns := half_source_trace ram pa walk hit in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va W2 = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch va walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W2 = true ->
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
  icache_byte_matches_ram ram ic ->
  (hit = true -> exists halfword, icache_lookup_half ic pa = Some halfword) ->
  fetch_half_using translate_addr_direct cfg cs (hart_tlb h) ic priv va txns (HalfOk half tlb' next) /\
  bus_txns_step bus txns ram ram /\
  icache_byte_matches_ram ram next /\
  exists fetched trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch_bytes (hart_pc h) va 2)
      (s, mem) (ST.FetchBytes_Success (width := 2) half) (fetched, mem) trace /\
    R_hart (set_tlb h tlb') fetched /\
    R_scalar_direct_translation_cache tlb' fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg cs priv mem half next txns bus Hsize Hrel Hcache Hpaging Hsatp Hcontrols
    Hlegal Halign Htranslate Hwalk Hrange Hpmp Hcoherent Hlookup.
  unfold next, txns, half_cache_after, half_source_trace.
  destruct hit.
  - destruct (Hlookup eq_refl) as (halfword & Hcached).
    destruct (scalar_sail_board_coherent_half_hit ram_size hid h s rom ram ic va pa tlb' walk halfword
      Hsize Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Halign Htranslate Hwalk Hrange Hpmp
      Hcoherent Hcached) as (Hsource & Hvalue & Hrun).
    rewrite Hvalue in Hsource, Hrun. split; [exact Hsource|].
    split; [exact Hwalk|]. split; [exact Hcoherent|exact Hrun].
  - destruct (scalar_sail_board_half_fetch_from_source ram_size hid h s rom ram ic va pa tlb' walk
      Hsize Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Halign Htranslate Hwalk Hrange Hpmp)
      as (Hsource & Hbus & Hrun).
    split; [exact Hsource|]. split; [exact Hbus|]. split; [|exact Hrun].
    now apply icache_insert_ram_half_preserves_bytes.
Qed.

Theorem scalar_sail_board_coherent_split_fetch ram_size hid h s rom ram
    pa1 pa2 tlb1 tlb2 low_walk high_walk lo_hit hi_hit :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let lo_half := ram_half ram pa1 in
  let hi_half := ram_half ram pa2 in
  let raw := bv_concat 32 hi_half lo_half in
  let ic0 := hart_icache h in
  let ic1 := half_cache_after ram ic0 pa1 lo_hit in
  let ic2 := half_cache_after ram ic1 pa2 hi_hit in
  let trace1 := half_source_trace ram pa1 low_walk lo_hit in
  let trace2 := half_source_trace ram pa2 high_walk hi_hit in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  is_compressed lo_half = false ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc low_walk (TransOk pa1 tlb1) ->
  translate_addr_direct cfg cs tlb1 priv AccFetch hi high_walk (TransOk pa2 tlb2) ->
  bus_txns_step (ram_bus_step base size) low_walk ram ram ->
  bus_txns_step (ram_bus_step base size) high_walk ram ram ->
  range_contains base size pa1 W2 = true ->
  range_contains base size pa2 W2 = true ->
  pmp_check (csr_pmp cs) priv pa1 W2 AccFetch = true ->
  pmp_check (csr_pmp cs) priv pa2 W2 AccFetch = true ->
  icache_byte_matches_ram ram ic0 ->
  (lo_hit = true -> exists halfword, icache_lookup_half ic0 pa1 = Some halfword) ->
  (hi_hit = true -> exists halfword, icache_lookup_half ic1 pa2 = Some halfword) ->
  fetch_instr_direct cfg h (trace1 ++ trace2) (FetchOk 4 raw (decode32 raw) tlb2 ic2) /\
  bus_txns_step (ram_bus_step base size) (trace1 ++ trace2) ram ram /\
  icache_byte_matches_ram ram ic2 /\
  exists fetched trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_Base raw) (fetched, mem) trace /\
    R_hart (set_tlb h tlb2) fetched /\
    R_scalar_direct_translation_cache tlb2 fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc hi cs priv base size mem lo_half hi_half raw ic0 ic1 ic2 trace1 trace2 Hsize
    Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Hrem HC Hbase Hlo Hhi Hbuslo Hbushi Hrange1 Hrange2
    Hpmp1 Hpmp2 Hcoherent Hhit1 Hhit2.
  destruct (ScalarAccessBoardSplitFetch.scalar_split_fetch_half_alignment pc Hrem)
    as (Hbit & Halign1 & Halign2).
  destruct (scalar_sail_board_coherent_half_choice ram_size hid h s rom ram
    ic0 pc pa1 tlb1 low_walk lo_hit Hsize Hrel Hcache Hpaging Hsatp Hcontrols
    Hlegal Halign1 Hlo Hbuslo Hrange1 Hpmp1 Hcoherent Hhit1)
    as (Hsrc1 & Hbus1 & Hcoherent1 & s1 & t1 & Hrun1 & Hrel1 & Hcache1 & Hframe1).
  assert (Hcontrols1 : scalar_board_sv39_controls s1).
  { destruct Hcontrols. constructor; rewrite Hframe1 by discriminate; assumption. }
  destruct (scalar_sail_board_coherent_half_choice ram_size hid (set_tlb h tlb1) s1 rom ram
    ic1 hi pa2 tlb2 high_walk hi_hit Hsize Hrel1 Hcache1 Hpaging Hsatp Hcontrols1 Hlegal
    Halign2 Hhi Hbushi Hrange2 Hpmp2 Hcoherent1 Hhit2)
    as (Hsrc2 & Hbus2 & Hcoherent2 & s2 & t2 & Hrun2 & Hrel2 & Hcache2 & Hframe2).
  split.
  { unfold raw. eapply Fetch_32Ok; [exact Hbit|exact Hsrc1|exact Hbase|exact Hsrc2]. }
  split; [eapply bus_txns_step_append; eassumption|]. split; [exact Hcoherent2|].
  assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
  assert (Hpc1 : ST.register_lookup sail_pc_reg s1 = pc)
    by exact (eq_sym (R_hart_pc _ _ Hrel1)).
  assert (Hword : bv_extract 0 2 lo_half = Z_to_bv 2 3)
    by now apply RvcFetchBaseHalfwordPC.ram_half_not_compressed_low2.
  destruct (sail_scalar_fetch_halfword_base board mem s s1 s2 lo_half
    (ST.FetchBytes_Success (width := 2) hi_half) t1 t2
    ltac:(now rewrite Hpc) HC Hword ltac:(now rewrite Hpc)
    ltac:(now rewrite Hpc) ltac:(now rewrite Hpc, sail_scalar_address_offset)) as (tr & Hrun).
  exists s2, tr. split; [exact Hrun|]. split; [exact Hrel2|]. split; [exact Hcache2|].
  intros r Hneq. now rewrite Hframe2, Hframe1.
Qed.

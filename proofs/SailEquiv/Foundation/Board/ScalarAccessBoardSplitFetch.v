(** * Sequencing both physical halves of a paged board instruction *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge BareFetch RamChunks FenceEquiv
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessBoardHalfFetchFromSource ScalarAccessHalfwordFetch ScalarAccessGeometry
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan JumpAlignment
  RvcFetchPhysical2 RvcFetchBaseHalfwordPC.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_split_fetch_half_alignment (pc : vaddr) :
  Z.rem (bv_unsigned pc) 4 = 2 ->
  bv_bit pc 0 = false /\ is_aligned pc W2 = true /\ is_aligned (bv_add_Z pc 2) W2 = true.
Proof.
  intro Hrem.
  destruct (RvcFetchPhysical2.mod4_two_low_bits pc Hrem) as (Hrem2 & _).
  assert (Hnonnegative : 0 <= bv_unsigned pc) by apply bv_unsigned_in_range.
  assert (Hmod : bv_unsigned pc mod 2 = 0)
    by (rewrite <- Z.rem_mod_nonneg by lia; exact Hrem2).
  split.
  { unfold bv_bit. change (Z.testbit (bv_unsigned pc) 0 = false).
    rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 1 0) by lia.
    change (2 ^ 1) with 2. now rewrite Hmod. }
  split; [unfold is_aligned; now apply bool_decide_true|].
  unfold is_aligned. apply bool_decide_true. rewrite bv_add_Z_unsigned.
  change (((bv_unsigned pc + 2) mod 18446744073709551616) mod 2 = 0).
  pose proof (Z.div_mod (bv_unsigned pc) 2 ltac:(lia)) as Hpc.
  rewrite Hmod in Hpc.
  pose proof (Z.div_mod (bv_unsigned pc + 2) 18446744073709551616 ltac:(lia)) as Hwrap.
  replace ((bv_unsigned pc + 2) mod 18446744073709551616)
    with ((bv_unsigned pc / 2 + 1 - 9223372036854775808 *
      ((bv_unsigned pc + 2) / 18446744073709551616)) * 2) by lia.
  apply Z_mod_mult.
Qed.

Theorem scalar_sail_board_split_fetch_from_source ram_size hid h s rom ram
    pa1 pa2 tlb1 tlb2 low_walk high_walk :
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
  let ic1 := icache_insert_half (hart_icache h) pa1 lo_half in
  let ic2 := icache_insert_half ic1 pa2 hi_half in
  let trace1 := low_walk ++ [ram_read_txn ram RFetch (pa1, W2)] in
  let trace2 := high_walk ++ [ram_read_txn ram RFetch (pa2, W2)] in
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
  fetch_instr_direct cfg h (trace1 ++ trace2) (FetchOk 4 raw (decode32 raw) tlb2 ic2) /\
  bus_txns_step (ram_bus_step base size) (trace1 ++ trace2) ram ram /\
  exists fetched trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_Base raw) (fetched, mem) trace /\
    R_hart (set_tlb h tlb2) fetched /\
    R_scalar_direct_translation_cache tlb2 fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc hi cs priv base size mem lo_half hi_half raw ic1 ic2 trace1 trace2 Hsize
    Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Hrem HC Hbase Hlo Hhi Hbuslo Hbushi Hrange1 Hrange2
    Hpmp1 Hpmp2.
  destruct (scalar_split_fetch_half_alignment pc Hrem) as (Hbit & Halign1 & Halign2).
  destruct (scalar_sail_board_half_fetch_from_source ram_size hid h s rom ram
    (hart_icache h) pc pa1 tlb1 low_walk Hsize Hrel Hcache Hpaging Hsatp Hcontrols
    Hlegal Halign1 Hlo Hbuslo Hrange1 Hpmp1)
    as (Hsrc1 & Hbus1 & s1 & t1 & Hrun1 & Hrel1 & Hcache1 & Hframe1).
  assert (Hcontrols1 : scalar_board_sv39_controls s1).
  { destruct Hcontrols. constructor; rewrite Hframe1 by discriminate; assumption. }
  destruct (scalar_sail_board_half_fetch_from_source ram_size hid (set_tlb h tlb1) s1 rom ram
    ic1 hi pa2 tlb2 high_walk Hsize Hrel1 Hcache1 Hpaging Hsatp Hcontrols1 Hlegal
    Halign2 Hhi Hbushi Hrange2 Hpmp2) as (Hsrc2 & Hbus2 & s2 & t2 & Hrun2 & Hrel2 & Hcache2 & Hframe2).
  split.
  { unfold raw. eapply Fetch_32Ok; [exact Hbit|exact Hsrc1|exact Hbase|exact Hsrc2]. }
  split; [eapply bus_txns_step_append; eassumption|].
  assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
  assert (Hpc1 : ST.register_lookup sail_pc_reg s1 = pc) by exact (eq_sym (R_hart_pc _ _ Hrel1)).
  assert (Hword : bv_extract 0 2 lo_half = Z_to_bv 2 3)
    by now apply RvcFetchBaseHalfwordPC.ram_half_not_compressed_low2.
  destruct (sail_scalar_fetch_halfword_base board mem s s1 s2 lo_half
    (ST.FetchBytes_Success (width := 2) hi_half) t1 t2
    ltac:(now rewrite Hpc) HC Hword ltac:(now rewrite Hpc)
    ltac:(now rewrite Hpc) ltac:(now rewrite Hpc, sail_scalar_address_offset)) as (tr & Hrun).
  exists s2, tr. split; [exact Hrun|]. split; [exact Hrel2|]. split; [exact Hcache2|].
  intros r Hneq. now rewrite Hframe2, Hframe1.
Qed.

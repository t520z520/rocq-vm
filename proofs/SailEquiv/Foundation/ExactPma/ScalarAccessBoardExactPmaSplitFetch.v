(** * Coherent split base instruction fetch under the exact runtime PMA table *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus PCBridge BareFetch RamChunks FenceEquiv JumpAlignment ICacheBoundary
  ScalarAccessBoardExactPmaHalfFetch ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardCoherentAlignedFetch ScalarAccessBoardSplitFetch ScalarAccessHalfwordFetch
  ScalarAccessGeometry ScalarAccessDirectTranslationCache Sv39EquivPmpScan RvcFetchBaseHalfwordPC.

Open Scope Z_scope.

Theorem scalar_exact_board_coherent_split_fetch ram_size h s low_regs fetched rom ram
    pa1 pa2 tlb1 tlb2 low_walk high_walk lo_hit hi_hit ttranslate1 ttranslate2 :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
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
  let ic1 := scalar_coherent_half_cache ram ic0 pa1 lo_hit in
  let ic2 := scalar_coherent_half_cache ram ic1 pa2 hi_hit in
  let trace1 := scalar_coherent_half_trace ram pa1 low_walk lo_hit in
  let trace2 := scalar_coherent_half_trace ram pa2 high_walk hi_hit in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_hart (set_tlb h tlb1) low_regs ->
  R_hart (set_tlb h tlb2) fetched ->
  R_scalar_direct_translation_cache tlb1 low_regs ->
  R_scalar_direct_translation_cache tlb2 fetched ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r low_regs = ST.register_lookup r s) ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r low_regs) ->
  scalar_exact_board_sv39_controls ram_size s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  is_compressed lo_half = false ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc low_walk (TransOk pa1 tlb1) ->
  translate_addr_direct cfg cs tlb1 priv AccFetch hi high_walk (TransOk pa2 tlb2) ->
  bus_txns_step (ram_bus_step base size) low_walk ram ram ->
  bus_txns_step (ram_bus_step base size) high_walk ram ram ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (s, mem) (Values.Ok (ST.Physaddr pa1, ST.PBMT_PMA, tt)) (low_regs, mem) ttranslate1 ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.translateAddr (ST.Virtaddr hi) (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (low_regs, mem) (Values.Ok (ST.Physaddr pa2, ST.PBMT_PMA, tt)) (fetched, mem) ttranslate2 ->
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
  exists trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_Base raw) (fetched, mem) trace /\
    R_hart (set_tlb h tlb2) fetched /\
    R_scalar_direct_translation_cache tlb2 fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc hi cs priv base size mem lo_half hi_half raw ic0 ic1 ic2 trace1 trace2 Hsize
    Hrel Hrel1 Hrel2 Hcache1 Hcache2 Hframe1 Hframe2 Hcontrols Hlegal Hrem HC Hbase Hlo Hhi
    Hwalk1 Hwalk2 Htranslate1 Htranslate2 Hrange1 Hrange2 Hpmp1 Hpmp2 Hcoherent Hhit1 Hhit2.
  destruct (ScalarAccessBoardSplitFetch.scalar_split_fetch_half_alignment pc Hrem)
    as (Hbit & Halign1 & Halign2).
  pose proof (scalar_exact_board_sv39_controls_after_translation ram_size s low_regs Hframe1 Hcontrols)
    as Hcontrols1.
  pose proof (scalar_exact_board_sv39_controls_after_translation ram_size low_regs fetched Hframe2 Hcontrols1)
    as Hcontrols2.
  destruct (scalar_exact_board_coherent_half_fetch ram_size h s low_regs rom ram pc pc ic0
    pa1 tlb1 low_walk lo_hit ttranslate1 Hsize Hrel Hrel1 Hcache1 Hframe1
    (scalar_exact_board_sv39_pma _ _ Hcontrols1) (scalar_exact_board_sv39_htif _ _ Hcontrols1)
    Hlegal Halign1 Hlo Hwalk1 Htranslate1 Hrange1 Hpmp1 Hcoherent Hhit1)
    as (Hsrc1 & Hbus1 & Hcoherent1 & t1 & Hrun1 & _ & _ & _).
  destruct (scalar_exact_board_coherent_half_fetch ram_size (set_tlb h tlb1) low_regs fetched rom ram pc hi ic1
    pa2 tlb2 high_walk hi_hit ttranslate2 Hsize Hrel1 Hrel2 Hcache2 Hframe2
    (scalar_exact_board_sv39_pma _ _ Hcontrols2) (scalar_exact_board_sv39_htif _ _ Hcontrols2)
    Hlegal Halign2 Hhi Hwalk2 Htranslate2 Hrange2 Hpmp2 Hcoherent1 Hhit2)
    as (Hsrc2 & Hbus2 & Hcoherent2 & t2 & Hrun2 & _ & _ & _).
  split.
  { unfold raw. eapply Fetch_32Ok; [exact Hbit|exact Hsrc1|exact Hbase|exact Hsrc2]. }
  split; [eapply bus_txns_step_append; eassumption|]. split; [exact Hcoherent2|].
  assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
  assert (Hpc1 : ST.register_lookup sail_pc_reg low_regs = pc) by exact (eq_sym (R_hart_pc _ _ Hrel1)).
  assert (Hword : bv_extract 0 2 lo_half = Z_to_bv 2 3)
    by now apply RvcFetchBaseHalfwordPC.ram_half_not_compressed_low2.
  destruct (sail_scalar_fetch_halfword_base board mem s low_regs fetched lo_half
    (ST.FetchBytes_Success (width := 2) hi_half) t1 t2
    ltac:(now rewrite Hpc) HC Hword ltac:(now rewrite Hpc)
    ltac:(now rewrite Hpc) ltac:(now rewrite Hpc, sail_scalar_address_offset)) as (tr & Hrun).
  exists tr. split; [exact Hrun|]. split; [exact Hrel2|]. split; [exact Hcache2|].
  intros r Hneq. now rewrite Hframe2, Hframe1.
Qed.

(** Generic exact-board Machine/Bare specialization for a cold, aligned RVC
    instruction fetch.  This intentionally stops at fetch: instruction
    semantics and retirement are left to the caller. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun HartStateEquiv SailPhysicalBus SailScalarPhysicalBus
  PCBridge ClockBridge JumpAlignment RamChunks PmpEquiv Sv39EquivPmpScan ScalarAccessPmpSlot16Trace
  BareFetch ScalarAccessPaging ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaAlignedFetch ScalarAccessBareTranslation
  ScalarAccessDirectTranslationCache ICacheBoundary
  ScalarAccessExactBoardAlignedRvcSlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_bare_cold_aligned_rvc_fetch_safe
    ram_size h s rom ram
    (Hnonempty : 0 < ram_size <= 0x80000000)
    (Hrel : R_hart h s)
    (Hcache : R_scalar_direct_translation_cache (hart_tlb h) s)
    (Hprofile : scalar_paging_registers (hart_csr h) (hart_priv h) s)
    (Hbare : translation_active (hart_csr h) (hart_priv h) = false)
    (Hlegal : sv39_pmp_addresses_legal (csr_pmp (hart_csr h)))
    (Htable : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
      scalar_exact_board_pma_regions ram_size)
    (Hhtif : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None)
    (Halign : Z.rem (bv_unsigned (hart_pc h)) 4 = 0)
    (HC : sail_misa_c_enabled s)
    (Hcompressed : is_compressed (ram_half ram (hart_pc h)) = true)
    (Hcoherent : icache_byte_matches_ram ram (hart_icache h))
    (Hram4 : range_contains
      (vb_ram_base (sail_rva20s64_board_config ram_size))
      (vb_ram_size (sail_rva20s64_board_config ram_size)) (hart_pc h) W4 = true)
    (Hpmp4 : pmp_check (csr_pmp (hart_csr h)) (hart_priv h)
      (hart_pc h) W4 AccFetch = true) :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let ic := icache_insert_half (hart_icache h) (hart_pc h)
    (ram_half ram (hart_pc h)) in
  fetch_instr_direct cfg h
    [ram_read_txn ram RFetch (hart_pc h, W2)]
    (FetchOk 2 (BitOps.zext32 (ram_half ram (hart_pc h)))
      (decode16 (ram_half ram (hart_pc h))) (hart_tlb h) ic) /\
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    [ram_read_txn ram RFetch (hart_pc h, W2)] ram ram /\
  icache_byte_matches_ram ram ic /\
  (exists tr,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_RVC (ram_half ram (hart_pc h))) (s, mem) tr /\
    Forall scalar_pmp_slot16_event_safe tr).
Proof.
  intros board cfg mem ic.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = pmp_sail_priv (hart_priv h)).
  { exact (R_hart_privilege h s Hrel). }
  assert (HrelFetch : R_hart (set_tlb h (hart_tlb h)) s).
  { destruct h; exact Hrel. }
  assert (Hpc : sail_pc s = hart_pc h).
  { symmetry. exact (R_hart_pc h s Hrel). }
  assert (HalignS : Z.rem (bv_unsigned (sail_pc s)) 4 = 0).
  { rewrite Hpc. exact Halign. }
  assert (HcompressedS : bv_extract 0 2 (ram_half ram (sail_pc s)) <> Z_to_bv 2 3).
  { rewrite Hpc. unfold is_compressed in Hcompressed.
    intro Heq. rewrite Heq in Hcompressed. discriminate. }
  assert (Hrange4S : range_contains (vb_ram_base board) (vb_ram_size board)
      (sail_pc s) W4 = true).
  { rewrite Hpc. exact Hram4. }
  assert (Hpmp4S : pmp_check (csr_pmp (hart_csr h)) (hart_priv h)
      (sail_pc s) W4 AccFetch = true).
  { rewrite Hpc. exact Hpmp4. }
  assert (Hdirect : translate_addr_direct cfg (hart_csr h) (hart_tlb h)
      (hart_priv h) AccFetch (hart_pc h) []
      (TransOk (hart_pc h) (hart_tlb h))).
  { apply TransDirect_Bare. exact Hbare. }
  destruct (sail_scalar_translate_bare board (hart_csr h) (hart_priv h)
      (hart_pc h) (ST.InstructionFetch tt) s mem Hprofile Hbare eq_refl)
    as (ttranslate & Htranslate).
  assert (Hwalk : bus_txns_step
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) [] ram ram)
    by constructor.
  destruct (scalar_exact_board_coherent_aligned_rvc_fetch
      ram_size h s s rom ram (hart_pc h) (hart_tlb h) [] false ttranslate
      Hnonempty Hrel HrelFetch Hcache
      (fun r Hr => eq_refl) Htable Hhtif Hlegal Halign HC Hcompressed
      Hdirect Hwalk Htranslate Hram4 Hpmp4 Hcoherent
      ltac:(discriminate))
    as (Hsource & Hbus & Hcache' & _ & _ & _ & _).
  split; [exact Hsource|].
  split; [exact Hbus|].
  split; [exact Hcache'|].
  destruct (sail_scalar_exact_board_aligned_bare_rvc_slot16_safe_run
      ram_size (hart_csr h) (hart_priv h) s rom ram Hnonempty
      (R_hart_pmp h s Hrel) Hlegal Hpriv Hprofile Hbare HalignS HC
      HcompressedS Hrange4S Hpmp4S Htable Hhtif)
    as (tsafe & HsafeRun & Hsafe).
  rewrite Hpc in HsafeRun.
  exists tsafe. exact (conj HsafeRun Hsafe).
Qed.

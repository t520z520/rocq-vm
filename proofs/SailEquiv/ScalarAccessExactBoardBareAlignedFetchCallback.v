(** Generic aligned Bare fetch callback: this is independent of the decoded
    instruction family and is suitable for BaseALU, FENCE.I, and other words. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardCoherentAlignedFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaAlignedFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessDirectTranslationCache.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBareTranslation.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPaging.
From RocqVMProofs.SailEquiv Require Import RamChunks BareFetch ICacheBoundary FenceEquiv.
From RocqVMProofs.SailEquiv Require Import Sv39EquivPmpScan.

Import ListNotations.
Open Scope Z_scope.

Local Definition bare_fetch_board := sail_rva20s64_board_config 0x80000000.
Local Definition bare_fetch_cfg := board_to_platform_cfg bare_fetch_board 0.
Local Definition bare_fetch_handle := sail_scalar_physical_effects bare_fetch_board.
Local Definition bare_fetch_bus :=
  ram_bus_step (vb_ram_base bare_fetch_board) (vb_ram_size bare_fetch_board).

Theorem scalar_exact_board_bare_aligned_fetch_callback
    sys h
    (Hcoherent : icache_byte_matches_ram (sys_ram sys) (hart_icache h))
    (Hpriv : hart_priv h = PrivM)
    (Hbare : translation_active (hart_csr h) (hart_priv h) = false)
    (Hlegal : sv39_pmp_addresses_legal (csr_pmp (hart_csr h)))
    (Halign : Z.rem (bv_unsigned (hart_pc h)) 4 = 0)
    (Hrange : range_contains (vb_ram_base bare_fetch_board)
      (vb_ram_size bare_fetch_board) (hart_pc h) W4 = true)
    (Hpmp : pmp_check (csr_pmp (hart_csr h)) PrivM (hart_pc h) W4 AccFetch = true)
    (Hlow : bv_extract 0 2 (ram_word32 (sys_ram sys) (hart_pc h)) = Z_to_bv 2 3) :
  let ram := sys_ram sys in
  let raw := ram_word32 ram (hart_pc h) in
  let txns := [ram_read_txn ram RFetch (hart_pc h, W2);
               ram_read_txn ram RFetch (bv_add_Z (hart_pc h) 2, W2)] in
  let ic1 := icache_insert_half (hart_icache h) (hart_pc h) (ram_half ram (hart_pc h)) in
  let ic := icache_insert_half ic1 (bv_add_Z (hart_pc h) 2)
      (ram_half ram (bv_add_Z (hart_pc h) 2)) in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  forall sampled,
  R_hart h sampled ->
  R_scalar_direct_translation_cache (hart_tlb h) sampled ->
  scalar_exact_board_sv39_controls 0x80000000 sampled ->
  fetch_instr_direct bare_fetch_cfg h txns
    (FetchOk 4 raw (decode32 raw) (hart_tlb h) ic) /\
  bus_txns_step bare_fetch_bus txns ram ram /\
  icache_byte_matches_ram ram ic /\
  exists fetched tf,
    sail_run bare_fetch_handle (Sail.fetch tt) (sampled, mem)
      (ST.F_Base raw) (fetched, mem) tf /\
    R_hart (set_tlb h (hart_tlb h)) fetched /\
    R_scalar_direct_translation_cache (hart_tlb h) fetched /\
    (forall r, r <> sail_tlb_reg ->
      ST.register_lookup r fetched = ST.register_lookup r sampled).
Proof.
  intros ram raw txns ic1 ic mem sampled Hrel Hcache Hcontrols.
  assert (Hprofile : scalar_paging_registers (hart_csr h) (hart_priv h) sampled).
  { unfold scalar_paging_registers. rewrite Hpriv. intros Hneq. contradiction. }
  assert (Hrel_fetch : R_hart (set_tlb h (hart_tlb h)) sampled).
  { destruct h. exact Hrel. }
  assert (Hdirect : translate_addr_direct bare_fetch_cfg (hart_csr h)
      (hart_tlb h) (hart_priv h) AccFetch (hart_pc h) []
      (TransOk (hart_pc h) (hart_tlb h))).
  { apply TransDirect_Bare. exact Hbare. }
  assert (Hwalk : bus_txns_step bare_fetch_bus [] ram ram) by constructor.
  destruct (sail_scalar_translate_bare bare_fetch_board (hart_csr h) (hart_priv h)
      (hart_pc h) (ST.InstructionFetch tt) sampled mem Hprofile Hbare eq_refl)
    as (ttranslate & Htranslate).
  assert (Hpmp_h : pmp_check (csr_pmp (hart_csr h)) (hart_priv h)
      (hart_pc h) W4 AccFetch = true) by now rewrite Hpriv.
  destruct (scalar_exact_board_coherent_aligned_fetch32 0x80000000 h sampled sampled
      (sys_rom sys) ram (hart_pc h) (hart_tlb h) [] false false ttranslate
      ltac:(lia) Hrel Hcache Hrel_fetch Hcache (fun _ _ => eq_refl)
      (scalar_exact_board_sv39_pma _ _ Hcontrols)
      (scalar_exact_board_sv39_htif _ _ Hcontrols) Hlegal Halign Hlow Hdirect Hwalk
      Htranslate Hrange Hpmp_h Hcoherent ltac:(discriminate) ltac:(discriminate))
    as (Hsource & Hbus & Hicache & tf & Hactual & Hframe & Hframe_cache & Hframe_regs).
  cbn [scalar_coherent_half_cache scalar_coherent_half_trace] in
    Hsource, Hbus, Hicache.
  change (fetch_instr_direct bare_fetch_cfg h txns
    (FetchOk 4 raw (decode32 raw) (hart_tlb h) ic)) in Hsource.
  change (bus_txns_step bare_fetch_bus txns ram ram) in Hbus.
  split; [exact Hsource|]. split; [exact Hbus|]. split; [exact Hicache|].
  exists sampled, tf. split; [exact Hactual|]. split; [exact Hframe|].
  exact (conj Hframe_cache Hframe_regs).
Qed.

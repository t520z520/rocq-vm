(** Exact-board Bare fetch of an uncompressed word at a two-byte offset. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Decode PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun HartStateEquiv PmpEquiv SailPhysicalBus SailScalarPhysicalBus
  PCBridge BareFetch RamChunks JumpAlignment ICacheBoundary FenceEquiv Sv39EquivPmpScan
  ScalarAccessBoardCoherentAlignedFetch
  ScalarAccessPaging ScalarAccessDirectTranslationCache ScalarAccessBareTranslation
  ScalarAccessBoardExactPmaSplitFetch ScalarAccessBoardExactPmaTranslationReflect.

Import ListNotations.
Open Scope Z_scope.

Local Definition residue2_exact_board := sail_rva20s64_board_config 0x80000000.
Local Definition residue2_exact_cfg := board_to_platform_cfg residue2_exact_board 0.
Local Definition residue2_exact_handle := sail_scalar_physical_effects residue2_exact_board.
Local Definition residue2_exact_bus :=
  ram_bus_step (vb_ram_base residue2_exact_board) (vb_ram_size residue2_exact_board).

Theorem scalar_exact_board_bare_residue_two_fetch_callback
    sys h
    (Hcoherent : icache_byte_matches_ram (sys_ram sys) (hart_icache h))
    (Hlegal : sv39_pmp_addresses_legal (csr_pmp (hart_csr h)))
    (Hpriv : hart_priv h = PrivM)
    (Hbare : translation_active (hart_csr h) (hart_priv h) = false)
    (Hrem : Z.rem (bv_unsigned (hart_pc h)) 4 = 2)
    (Hbase : is_compressed (ram_half (sys_ram sys) (hart_pc h)) = false)
    (Hrange_low : range_contains (vb_ram_base residue2_exact_board)
      (vb_ram_size residue2_exact_board) (hart_pc h) W2 = true)
    (Hrange_high : range_contains (vb_ram_base residue2_exact_board)
      (vb_ram_size residue2_exact_board) (bv_add_Z (hart_pc h) 2) W2 = true)
    (Hpmp_low : pmp_check (csr_pmp (hart_csr h)) PrivM
      (hart_pc h) W2 AccFetch = true)
    (Hpmp_high : pmp_check (csr_pmp (hart_csr h)) PrivM
      (bv_add_Z (hart_pc h) 2) W2 AccFetch = true) :
  let ram := sys_ram sys in
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let raw := ram_word32 ram pc in
  let txns := [ram_read_txn ram RFetch (pc, W2);
               ram_read_txn ram RFetch (hi, W2)] in
  let ic1 := icache_insert_half (hart_icache h) pc (ram_half ram pc) in
  let ic := icache_insert_half ic1 hi (ram_half ram hi) in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  forall sampled,
  R_hart h sampled ->
  R_scalar_direct_translation_cache (hart_tlb h) sampled ->
  scalar_exact_board_sv39_controls 0x80000000 sampled ->
  sail_misa_c_enabled sampled ->
  fetch_instr_direct residue2_exact_cfg h txns
    (FetchOk 4 raw (decode32 raw) (hart_tlb h) ic) /\
  bus_txns_step residue2_exact_bus txns ram ram /\
  icache_byte_matches_ram ram ic /\
  exists fetched tf,
    sail_run residue2_exact_handle (Sail.fetch tt) (sampled, mem)
      (ST.F_Base raw) (fetched, mem) tf /\
    R_hart (set_tlb h (hart_tlb h)) fetched /\
    R_scalar_direct_translation_cache (hart_tlb h) fetched /\
    (forall r, r <> sail_tlb_reg ->
      ST.register_lookup r fetched = ST.register_lookup r sampled).
Proof.
  intros ram pc hi raw txns ic1 ic mem sampled Hrel_sampled Hcache_sampled Hcontrols_sampled HC.
  assert (Hprofile : scalar_paging_registers (hart_csr h) (hart_priv h) sampled).
  { unfold scalar_paging_registers. rewrite Hpriv. intros Hneq. contradiction. }
  assert (Hrel_fetch : R_hart (set_tlb h (hart_tlb h)) sampled).
  { destruct h. exact Hrel_sampled. }
  assert (Hdirect_low : translate_addr_direct residue2_exact_cfg (hart_csr h)
      (hart_tlb h) (hart_priv h) AccFetch pc [] (TransOk pc (hart_tlb h))).
  { apply TransDirect_Bare. exact Hbare. }
  assert (Hdirect_high : translate_addr_direct residue2_exact_cfg (hart_csr h)
      (hart_tlb h) (hart_priv h) AccFetch hi [] (TransOk hi (hart_tlb h))).
  { apply TransDirect_Bare. exact Hbare. }
  assert (Hwalk : bus_txns_step residue2_exact_bus [] ram ram) by constructor.
  destruct (sail_scalar_translate_bare residue2_exact_board (hart_csr h) (hart_priv h)
      pc (ST.InstructionFetch tt) sampled mem Hprofile Hbare eq_refl)
    as (ttranslate_low & Htranslate_low).
  destruct (sail_scalar_translate_bare residue2_exact_board (hart_csr h) (hart_priv h)
      hi (ST.InstructionFetch tt) sampled mem Hprofile Hbare eq_refl)
    as (ttranslate_high & Htranslate_high).
  pose proof (eq_ind_r (fun priv => pmp_check (csr_pmp (hart_csr h))
    priv pc W2 AccFetch = true) Hpmp_low Hpriv) as Hpmp_low'.
  pose proof (eq_ind_r (fun priv => pmp_check (csr_pmp (hart_csr h))
    priv hi W2 AccFetch = true) Hpmp_high Hpriv) as Hpmp_high'.
  destruct (scalar_exact_board_coherent_split_fetch 0x80000000 h sampled sampled sampled
      (sys_rom sys) ram pc hi (hart_tlb h) (hart_tlb h) [] [] false false
      ttranslate_low ttranslate_high ltac:(lia)
      Hrel_sampled Hrel_fetch Hrel_fetch Hcache_sampled Hcache_sampled
      (fun _ _ => eq_refl) (fun _ _ => eq_refl) Hcontrols_sampled Hlegal Hrem HC Hbase
      Hdirect_low Hdirect_high Hwalk Hwalk Htranslate_low Htranslate_high
      Hrange_low Hrange_high Hpmp_low' Hpmp_high' Hcoherent
      ltac:(discriminate) ltac:(discriminate))
    as (Hsource & Hbus & Hcache & trace & Hactual & Hframe & Hframe_cache & Hframe_regs).
  cbn [scalar_coherent_half_trace scalar_coherent_half_cache] in Hsource, Hbus, Hcache.
  change (fetch_instr_direct residue2_exact_cfg h txns
    (FetchOk 4 raw (decode32 raw) (hart_tlb h) ic)) in Hsource.
  change (bus_txns_step residue2_exact_bus txns ram ram) in Hbus.
  split; [exact Hsource|]. split; [exact Hbus|]. split; [exact Hcache|].
  exists sampled, trace. split; [exact Hactual|]. split; [exact Hframe|].
  exact (conj Hframe_cache Hframe_regs).
Qed.

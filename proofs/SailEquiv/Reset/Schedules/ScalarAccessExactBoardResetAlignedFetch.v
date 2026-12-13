(** * Narrow exact-reset aligned fetch provider for the cold FENCE.I proof.
    Extracts the exact aligned-fetch construction from
    ScalarAccessBoardExactPmaResetFenceIRaw without importing its macro replay,
    fetch-total, or combined reset-base phase dependencies. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaAlignedFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBareTranslation.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPaging.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSampledNoIrq.
From RocqVMProofs.SailEquiv Require Import ScalarPagingProfilePreservation.
From RocqVMProofs.SailEquiv Require Import SatpModePreservation.
From RocqVMProofs.SailEquiv Require Import PmpAddressPreservation.
From RocqVMProofs.SailEquiv Require Import Sv39EquivPmpScan.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import SailIrqUpdate.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import BareFetch.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import ScalarAccessDirectTranslationCache.
From RocqVMProofs.SailEquiv Require Import FenceEquiv.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardCoherentAlignedFetch.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_fencei_lean_fetch ram disk sectors
    (Hword : bv_extract 0 2 (ram_word32 ram (hart_pc scalar_board_reset_hart)) =
      Z_to_bv 2 3) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let txns := fetch32_txns ram (hart_pc h) in
  exists filled tf,
    fetch_instr_direct (board_to_platform_cfg board 0) h txns
      (FetchOk 4 (ram_word32 ram (hart_pc h)) (decode32 (ram_word32 ram (hart_pc h)))
        (hart_tlb h) filled) /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      txns (sys_ram sys) (sys_ram sys) /\
    icache_byte_matches_ram (sys_ram sys) filled /\
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (sampled, mem) (ST.F_Base (ram_word32 ram (hart_pc h)))
      (sampled, mem) tf /\
    R_hart (set_tlb h (hart_tlb h)) sampled /\
    R_scalar_direct_translation_cache (hart_tlb h) sampled.
Proof.
  intros board sys h s mem sampled txns.
  set (raw := ram_word32 ram (hart_pc h)).
  assert (Hsize : 4 <= 0x80000000 <= 0x80000000) by lia.
  assert (Hsize' : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors
    Hsize) as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s 0 false
    Hboundary) as (_ & _ & _ & Hsample & Hcache & Hcontrols & _ & _).
  assert (Hpaging : hart_scalar_paging_profile h) by apply reset_hart_scalar_paging_profile.
  assert (Hsatp : hart_satp_mode_legal h) by apply reset_hart_satp_mode_legal.
  assert (Hpmp : sv39_pmp_addresses_legal (csr_pmp (hart_csr h))) by
    apply reset_hart_pmp_addresses_legal.
  pose proof (scalar_paging_registers_from_hart h sampled (hart_priv h)
    Hsample Hpaging Hsatp) as Htranslation_profile.
  assert (Hbare : translation_active (hart_csr h) (hart_priv h) = false)
    by reflexivity.
  destruct (sail_scalar_translate_bare board (hart_csr h) (hart_priv h)
    (hart_pc h) (ST.InstructionFetch tt) sampled mem Htranslation_profile
    Hbare eq_refl) as (ttranslate & Htranslate).

  assert (Hsource_translation :
    translate_addr_direct (board_to_platform_cfg board 0) (hart_csr h)
      (hart_tlb h) (hart_priv h) AccFetch (hart_pc h) []
      (TransOk (hart_pc h) (hart_tlb h))).
  { apply TransDirect_Bare. exact Hbare. }
  assert (Hcoherent : icache_byte_matches_ram (sys_ram sys) (hart_icache h))
    by apply icache_byte_matches_ram_empty.
  destruct (scalar_exact_board_coherent_aligned_fetch32 0x80000000 h sampled
    sampled (sys_rom sys) (sys_ram sys) (hart_pc h) (hart_tlb h) [] false false
    ttranslate Hsize' Hsample Hcache Hsample Hcache (fun _ _ => eq_refl)
    (scalar_exact_board_sv39_pma _ _ Hcontrols)
    (scalar_exact_board_sv39_htif _ _ Hcontrols) Hpmp
    scalar_board_reset_pc_aligned Hword Hsource_translation ltac:(constructor)
    Htranslate (scalar_board_reset_pc_in_ram 0x80000000 ltac:(lia)) eq_refl
    Hcoherent ltac:(discriminate) ltac:(discriminate))
    as (Hsource_fetch & Hbus & Hicache & tf & Hfetch & Hfetched
      & Hfetched_cache & Hframe).
  eexists _, tf.
  split; [exact Hsource_fetch|].
  split; [exact Hbus|].
  split; [exact Hicache|].
  split; [exact Hfetch|].
  split; [exact Hfetched|].
  exact Hfetched_cache.
Qed.

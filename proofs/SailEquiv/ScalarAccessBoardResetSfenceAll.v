(** * Initialized execution of a Bare full S-stage fence *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge FenceEquiv
  SeqMacroOutcome BoundaryOutcomeAgreement RamChunks BareFetch IrqEquivTimerProfile
  IrqEquivUpdateFull ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardBareFetch
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ScalarAccessBoardSfenceAll ScalarAccessSfenceAllDecode ScalarAccessBoardBareSfenceAll
  ScalarAccessBoardInitialBare ActualResetRHart MachineRegisterEquiv ScalarAccessUpdateMip PmpEquiv PmpAddressPreservation.

Import ListNotations.
Open Scope Z_scope.


Local Opaque ActualResetRHart.actual_reset_final.

Theorem scalar_sail_board_reset_sfence_all_macro `{FloatOps} ram_size ram disk sectors step_no :
  let board := sail_rva20s64_board_config ram_size in
  let sys := scalar_board_reset_sys ram_size ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_board_reset_sail_state ram_size in
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pc (ram_half ram pc))
    hi (ram_half ram hi) in
  let trace_source := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (hi, W2)] in
  let h' := set_sbuf (retire_to (set_icache (set_tlb h ∅) ic) (bv_add_Z pc 4)) [] in
  let sys' := scalar_source_board_tick (scalar_source_board h' sys ram) in
  4 <= ram_size <= 0x80000000 ->
  ram_word32 ram pc = scalar_sfence_all_word ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation HRetired trace_source) h' ram /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s (mkSailPhysicalMemory (sys_rom sys) ram) false final
      (mkSailPhysicalMemory (sys_rom sys) ram) trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) step_no false
      s (mkSailPhysicalMemory (sys_rom sys) ram) false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys' h' final /\
    R_scalar_board_boundary sys' h' final.
Proof.
  intros board sys h s pc hi ic trace_source h' sys' Hsize Hencoding.
  destruct (scalar_board_reset_starts_at_bare_boundary ram_size ram disk sectors Hsize)
    as (Hboundary & Halign & Hrange & Hwait & _ & Hnone & Hcycle & Hretire).
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { change (@eq_vec 1 (Sail._get_Misa_S
      (ST.register_lookup (ST.R_bitvector_64 ST.misa) s)) ('b"1") = true).
    pose proof (R_mc_misa _ _ (R_hart_machine_csrs _ _
      (scalar_boundary_hart_related _ _ _ Hboundary))) as Hmisa.
    change (ST.register_lookup (ST.R_bitvector_64 ST.misa) s = csr_misa (hart_csr h)) in Hmisa.
    rewrite Hmisa. reflexivity. }
  assert (Hpmp : pmp_check (csr_pmp (hart_csr h)) (hart_priv h) pc W4 AccFetch = true).
  { rewrite pmp_check_all_off; [reflexivity|intros; reflexivity]. }
  assert (Hzero : forall p, Sail.counter_priv_filter_bit (Z_to_bv 64 0) p = ('b"0")).
  { destruct p; reflexivity. }
  apply (scalar_sail_board_bare_sfence_all_macro ram_size sys h s step_no
    ltac:(lia) Hboundary HS Hwait Hnone ltac:(now left)
    (reset_hart_scalar_paging_profile _ _ _) (reset_hart_satp_mode_legal _ _ _)
    eq_refl Halign Hencoding Hrange Hpmp (reset_hart_pmp_addresses_legal _ _ _)).
  - change (Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg)
        (sail_mip_before_callback (scalar_board_reset_sail_state ram_size)))
      (ST.register_lookup sail_priv_reg (sail_mip_before_callback s)) = ('b"0")).
    rewrite Hcycle. apply Hzero.
  - change (Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg)
        (sail_mip_before_callback (scalar_board_reset_sail_state ram_size)))
      (ST.register_lookup sail_priv_reg (sail_mip_before_callback s)) = ('b"0")).
    rewrite Hretire. apply Hzero.
Qed.

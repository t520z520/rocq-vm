(** * First reset-boundary Bare ADDI macro instance *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Hart CSR Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailWordOps SailPhysicalBus SailScalarPhysicalBus SailMacro SeqMacroOutcome BoundaryOutcomeAgreement ClockBridge SailBoardInputs
  IrqEquivTimerProfile IrqEquivUpdateFull ActualResetRHart
  ScalarAccessBoardInitialBare ScalarAccessBoardBareIntWrite
  ScalarAccessBoardControls ScalarAccessSourceBoardMacro ScalarAccessBoardBoundaryComposition ScalarAccessBoardBoundary ScalarAccessBoardTranslationProfile BareFetch RamChunks StoreBuffer
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  DecodedBaseALU RvcBaseHalfwordFamilies HartStateEquiv MachineRegisterEquiv
  PmpEquiv PmpAddressPreservation.

Import ListNotations.
Open Scope Z_scope.
Local Opaque ActualResetRHart.actual_reset_final.

(** The macro theorem is specialized to ADDI x0,x0,0 at the initialized reset
    PC. The fetch and counter facts follow from
    [scalar_board_reset_starts_at_bare_boundary]; the code word assumption
    keeps the RAM image explicit. *)
Theorem scalar_sail_board_reset_addi_zero_macro `{FloatOps}
    ram_size ram disk sectors step_no :
  let board := sail_rva20s64_board_config ram_size in
  let h := scalar_board_reset_hart in
  let s := scalar_board_reset_sail_state ram_size in
  let sys := scalar_board_reset_sys ram_size ram disk sectors in
  let c := BaseImm ST.ADDI (Z_to_bv 12 0) (Z_to_bv 5 0) in
  let rd := Z_to_bv 5 0 in
  let pc := hart_pc h in
  let raw := ram_word32 ram pc in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pc (ram_half ram pc))
    (bv_add_Z pc 2) (ram_half ram (bv_add_Z pc 2)) in
  let txns := [ram_read_txn ram RFetch (pc, W2);
    ram_read_txn ram RFetch (bv_add_Z pc 2, W2)] in
  let h_final := set_sbuf
    (retire_to (write_xreg (set_icache (set_tlb h (hart_tlb h)) ic) rd (base_alu_value c h))
      (bv_add_Z pc 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  forall
  (Hsize : 4 <= ram_size <= 0x80000000)
  (Hraw : raw = encode_base_alu c rd),
  exists final trace,
    hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s (mkSailPhysicalMemory (sys_rom sys) ram) false final
      (mkSailPhysicalMemory (sys_rom sys) ram) trace /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board h s sys c rd pc raw ic txns h_final sys_final
    Hsize Hraw.
  destruct (scalar_board_reset_starts_at_bare_boundary ram_size ram disk sectors Hsize)
    as (Hboundary & Halign & Hrange & Hwait & _ & Hnone & Hcy & Hret).
  assert (Hprofile : hart_scalar_paging_profile h) by apply reset_hart_scalar_paging_profile.
  assert (Hsatp : hart_satp_mode_legal h) by apply reset_hart_satp_mode_legal.
  assert (Hbare : translation_active (hart_csr h) (hart_priv h) = false) by reflexivity.
  assert (Hlegal : sv39_pmp_addresses_legal (csr_pmp (hart_csr h)))
    by apply reset_hart_pmp_addresses_legal.
  assert (Hpmp : pmp_check (csr_pmp (hart_csr h)) (hart_priv h) pc W4 AccFetch = true).
  { rewrite pmp_check_all_off; [reflexivity | intros; reflexivity]. }
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { unfold sail_r_misa. change (@eq_vec 1 (Sail._get_Misa_S
      (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true).
    unfold s.
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _
      (scalar_boundary_hart_related _ _ _ Hboundary))). reflexivity. }
  assert (Hcycle : Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) (sail_mip_before_callback s))
    (ST.register_lookup sail_priv_reg (sail_mip_before_callback s)) = ('b"0")).
  { unfold s. rewrite Hcy.
    destruct (ST.register_lookup sail_priv_reg
      (sail_mip_before_callback (scalar_board_reset_sail_state ram_size))); reflexivity. }
  assert (Hretire : Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) (sail_mip_before_callback s))
    (ST.register_lookup sail_priv_reg (sail_mip_before_callback s)) = ('b"0")).
  { unfold s. rewrite Hret.
    destruct (ST.register_lookup sail_priv_reg
      (sail_mip_before_callback (scalar_board_reset_sail_state ram_size))); reflexivity. }
  assert (Hlow : bv_extract 0 2 raw = Z_to_bv 2 3).
  { rewrite Hraw. apply encode_base_alu_low_two. }
  destruct (@scalar_sail_board_bare_base_alu_macro H ram_size sys h s step_no c rd
    Hsize Hboundary HS Hwait Hnone Hprofile Hsatp Hbare Halign Hlow Hraw Hrange Hpmp Hlegal
    Hcycle Hretire)
    as (final & trace & Hmain & Hsail & Hout & Hexecution & Hfinal_boundary).
  exists final, trace. split; [exact Hmain|]. split; [exact Hsail|]. now split.
Qed.

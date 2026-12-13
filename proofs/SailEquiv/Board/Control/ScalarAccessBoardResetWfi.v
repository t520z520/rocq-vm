(** * An actual WFI instruction at the initialized Sail board boundary *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Hart CSR Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  SailMacro SeqMacroOutcome BoundaryOutcomeAgreement ClockBridge SailBoardInputs
  IrqEquivTimerProfile IrqEquivUpdateFull ActualResetRHart BareFetch RamChunks
  HartStateEquiv MachineRegisterEquiv PmpEquiv PmpAddressPreservation
  ScalarAccessBoardInitialBare ScalarAccessBoardInitialBareWfi ScalarAccessBoardWfiEntry
  ScalarAccessSourceBoardMacro ScalarAccessBoardBoundaryComposition ScalarAccessBoardBoundary
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan WfiEquiv_ActiveBody.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Opaque ActualResetRHart.actual_reset_final.

Theorem scalar_sail_board_reset_wfi_macro `{FloatOps} ram_size ram disk sectors step_no :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let h := scalar_board_reset_hart in
  let s := scalar_board_reset_sail_state ram_size in
  let sys := scalar_board_reset_sys ram_size ram disk sectors in
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pc (ram_half ram pc))
    hi (ram_half ram hi) in
  let txns := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (hi, W2)] in
  let h' := enter_wfi cfg (set_icache (set_tlb h (hart_tlb h)) ic) 4 in
  let sys' := scalar_source_board_tick (scalar_source_board h' sys ram) in
  4 <= ram_size <= 0x80000000 ->
  ram_word32 ram pc = wfi_base_word ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation HWfiEntered txns) h' ram /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s (mkSailPhysicalMemory (sys_rom sys) ram) true final
      (mkSailPhysicalMemory (sys_rom sys) ram) trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) step_no false
      s (mkSailPhysicalMemory (sys_rom sys) ram) true trace HWfiEntered /\
    hart_wait h' = true /\
    scalar_board_macro_execution board step_no sys h s sys' h' final /\
    R_scalar_board_boundary sys' h' final.
Proof.
  intros board cfg h s sys pc hi ic txns h' sys' Hsize Hraw.
  destruct (scalar_board_reset_starts_at_bare_boundary ram_size ram disk sectors Hsize)
    as (Hboundary & Halign & Hrange & Hwait & _ & Hnone & _).
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { change (@eq_vec 1 (Sail._get_Misa_S
      (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true).
    unfold s.
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _
      (scalar_boundary_hart_related _ _ _ Hboundary))). reflexivity. }
  assert (Hpmp : pmp_check (csr_pmp (hart_csr h)) (hart_priv h) pc W4 AccFetch = true).
  { rewrite pmp_check_all_off; [reflexivity|intros; reflexivity]. }
  destruct (scalar_sail_board_wfi_entry_macro ram_size sys h s step_no
    ltac:(lia) Hboundary HS Hwait Hnone ltac:(now left)
    (reset_hart_scalar_paging_profile _ _ _) (reset_hart_satp_mode_legal _ _ _)
    eq_refl Halign Hraw Hrange Hpmp (reset_hart_pmp_addresses_legal _ _ _) eq_refl
    ltac:(apply (proj1 (scalar_board_reset_wfi_entry_counter_filters_clear ram_size ram disk sectors _ Hsize))))
    as (trace & Hsource & Hsail & Houtcome & Hrelated & Hmacro & Hfinal).
  eexists _, trace. split; [exact Hsource|]. split; [exact Hsail|].
  split; [exact Houtcome|]. split; [reflexivity|now split].
Qed.

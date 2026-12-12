(** * Exact board source and Sail fetch relation *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv FenceEquiv
  ScalarAccessBoardFetchReplay ScalarAccessDirectTranslationCache.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_exact_board_fetch_match_witness h s rom ram txns source result final_tlb fetched trace : Prop :=
  let mem := mkSailPhysicalMemory rom ram in
  fetch_instr_direct cfg h txns source /\
  bus_txns_step bus txns ram ram /\
  scalar_board_fetch_agrees final_tlb source result /\
  sail_run handle (Sail.fetch tt) (s, mem) result (fetched, mem) trace /\
  R_hart (set_tlb h final_tlb) fetched /\
  R_scalar_direct_translation_cache final_tlb fetched /\
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).


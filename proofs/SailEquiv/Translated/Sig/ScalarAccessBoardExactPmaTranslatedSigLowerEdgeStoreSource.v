(** * Source-side store fault for a split access crossing the lower SIG edge *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslatedSigLowerEdgeStoreGeometry.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_sig_lower_edge_store_fault_source
    cs priv tlb va pa w tlb' walk sys sys_walk (source : word64) :
  let eff := effective_priv cs priv AccStore in
  bv_unsigned pa < 0x0C000000 < bv_unsigned pa + width_bytes_Z w ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys_walk ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
    (word_to_le_bytes w source) walk (StoreFault ExcStoreAccessFault va [] tlb') /\
  bus_txns_step bus walk sys sys_walk.
Proof.
  intros eff Hedge Hactive Htranslate Hwalk.
  destruct (scalar_translated_sig_lower_edge_store_geometry cs priv tlb va walk pa tlb' w
    Htranslate Hedge) as (Halign & len & second & Hplan & Hdeny).
  split; [|exact Hwalk].
  unfold store_scalar_using. rewrite Halign.
  change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w) (word_to_le_bytes w source)
    walk (StoreFault ExcStoreAccessFault va [] tlb')).
  rewrite Hactive, Hplan.
  eapply ScalarWriteRangesPmaFault; eassumption.
Qed.

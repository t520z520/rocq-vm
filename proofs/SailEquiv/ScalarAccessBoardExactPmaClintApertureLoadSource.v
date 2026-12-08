(** * Source load routing for every Bare request intersecting CLINT *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MemComposition
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintApertureAlignedLoad
  ScalarAccessBoardExactPmaClintApertureMisalignedLoad.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_clint_aperture_load_source pa w cs priv tlb sys :
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  translation_active cs (effective_priv cs priv AccLoad) = false ->
  exists txns result,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa w txns result /\
    bus_txns_step (bus_route_step board (MasterHart 0)) txns sys sys /\
    if is_aligned pa w then
      match pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa w AccLoad with
      | false => txns = [] /\ result = LoadFault ExcLoadAccessFault pa tlb
      | true =>
          match sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w with
          | None =>
              txns = [scalar_clint_window_load_fault_txn pa w] /\
              result = LoadFault ExcLoadAccessFault pa tlb
          | Some _ =>
              exists v,
                sail_clint_transaction 0x02000000 0xC0000 (BusLoad pa w RData)
                  (sys_clint sys) = (BusOk v, sys_clint sys) /\
                txns = [(BusLoad pa w RData, BusOk v)] /\
                result = LoadOk (word_to_le_bytes w v) tlb
          end
      end
    else exists fault, result = LoadFault ExcLoadAccessFault fault tlb /\
      scalar_clint_aperture_misaligned_load_trace pa w cs priv sys fault txns.
Proof.
  intros Hstart Hend Hbare.
  destruct (is_aligned pa w) eqn:Halign.
  - exact (scalar_exact_board_clint_aperture_aligned_load pa w cs priv tlb sys
      Hstart Hend Halign Hbare).
  - destruct (scalar_exact_board_clint_aperture_misaligned_load_fault_trace pa w cs priv tlb sys
      Hstart Hend Halign Hbare) as (fault & txns & Hload & Hbus & Htrace).
    exists txns, (LoadFault ExcLoadAccessFault fault tlb).
    split; [exact Hload|]. split; [exact Hbus|].
    exists fault. exact (conj eq_refl Htrace).
Qed.

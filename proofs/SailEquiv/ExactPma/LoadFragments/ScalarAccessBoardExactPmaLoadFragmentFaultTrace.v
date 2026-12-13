(** * Served source transactions before an exact-board fragment LOAD trap *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailScalarPhysicalBus RamChunks
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamRange
  ScalarAccessBoardExactPmaSplitLoadRangeFaultReflect ScalarAccessBoardSourceTranslationFault
  ScalarAccessSourceRamTrace ScalarAccessSourceFetchReadPrefix
  ScalarAccessReadRangeFaultSuccessTrace ScalarAccessSourceReadRangesFullDeterminism.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_load_fragment_fault_trace_success
    s ram cs priv tlb va len rest txns exc target data_tlb walk :
  (1 <= len <= 8)%nat ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  scalar_exact_board_load_fragment_route cs priv tlb va len txns exc target data_tlb walk ->
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    ((va, len) :: rest) txns (LoadFault exc target data_tlb) ->
  bus_txns_step bus txns ram ram ->
  Forall scalar_ram_load_store_success txns.
Proof.
  intros Hlen Htable Hroute Hsource Hbus.
  destruct Hroute as [(Htrans & Htlb & Htxns)|
    (pa & Hexc & Htrans & [(Hpma & Hva & Htxns)|
      (fault & reads & Hdenied & Hva & Htxns & Hrange)])].
  - subst txns.
    exact (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb priv
      AccLoad va walk exc ram ltac:(lia) Htrans Hbus).
  - subst txns. exact (scalar_direct_success_translation_load_store_trace
      cfg cs tlb priv AccLoad va walk pa data_tlb Htrans).
  - subst txns target exc.
    pose proof (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans) as Hwalk_loads.
    destruct (scalar_ram_read_prefix (vb_ram_base board) (vb_ram_size board)
      walk reads ram ram Hwalk_loads Hbus) as (Hwalk_bus & Hreads_bus).
    destruct (scalar_exact_board_ram_range_permissions 0x80000000 s pa len false
      ltac:(lia) Hlen Hrange Htable) as (Hpma & _ & Hnowrap & _).
    unfold sail_physical_byte_range in Hrange.
    apply bool_decide_eq_true_1 in Hrange as [Hlo Hhi].
    destruct (scalar_ram_read_first_denied_prefix_success cs (effective_priv cs priv AccLoad)
      [] pa len pma_ram_attrs fault (vb_ram_base board) (vb_ram_size board) ram
      Hlen eq_refl Hdenied Hlo Hhi Hnowrap) as (prefix & count & Hchunks & Hprefix & Hsuccess & _).
    assert (Hcanonical : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      ((va, len) :: rest) (walk ++ prefix)
      (LoadFault ExcLoadAccessFault (scalar_fault_address va pa fault) data_tlb)).
    { eapply ScalarReadRangesAccessFault with (attrs := pma_ram_attrs).
      - exact Htrans.
      - exact Hpma.
      - left. reflexivity.
      - exact Hchunks. }
    assert (Hcanonical_bus : bus_txns_step bus (walk ++ prefix) ram ram).
    { exact (bus_txns_step_append bus walk prefix ram ram ram Hwalk_bus Hprefix). }
    destruct (scalar_direct_read_ranges_ram_outcome_deterministic
      (vb_ram_base board) (vb_ram_size board) ram cfg cs priv [] tlb ((va, len) :: rest)
      (walk ++ reads) (walk ++ prefix) _ _ Hsource Hcanonical Hbus Hcanonical_bus) as (Hsame & _).
    rewrite Hsame. apply Forall_app. split; [|exact Hsuccess].
    exact (scalar_direct_success_translation_load_store_trace
      cfg cs tlb priv AccLoad va walk pa data_tlb Htrans).
Qed.

(** Recover the complete value and physical route of a served RAM fragment. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus ScalarAccessBoardRamPma
  ScalarAccessServedSingleReadRange ScalarAccessServedReadChunkRange
  ScalarAccessReadRangeSource ScalarAccessSourceReadDeterminism.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_source_served_read_fragment_bytes
    cs priv tlb va len txns bytes final_tlb ram :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step 0x80000000 0x80000000 in
  let eff := effective_priv cs priv AccLoad in
  (1 <= len <= 8)%nat ->
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)] txns
    (LoadOk bytes final_tlb) ->
  bus_txns_step bus txns ram ram ->
  exists pa walk,
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa final_tlb) /\
    bus_txns_step bus walk ram ram /\
    scalar_first_denied
      (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = None /\
    sail_physical_byte_range 0x80000000 0x80000000 pa len = true /\
    bytes = mem_read_bytes ram pa len.
Proof.
  intros board cfg bus eff Hlen Hsource Hbus.
  destruct (scalar_served_singleton_read_route 0x80000000 0x80000000 cfg cs priv
    tlb va len txns bytes final_tlb ram Hsource Hbus)
    as (pa & attrs & walk & reads & _ & Htrans & Hpma & Hallow & Hread & Hwalk & Hreads).
  pose proof (scalar_served_physical_read_in_board_ram 0x80000000 cs eff AccLoad
    pa len attrs [] reads bytes ram ltac:(lia) Hlen Hread Hreads) as Hrange.
  pose proof Hrange as Hbounds.
  change (sail_physical_byte_range 0x80000000 0x80000000 pa len = true) in Hbounds.
  unfold sail_physical_byte_range in Hbounds.
  apply bool_decide_eq_true_1 in Hbounds as [Hlo Hhi].
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). lia. }
  destruct (scalar_sail_board_ram_pma_allows 0x80000000 0 pa (Z.of_nat len)
    ltac:(lia) ltac:(lia) Hlo Hhi Hvalid) as (Hram_pma & _ & _).
  change (pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some pma_ram_attrs)
    in Hram_pma.
  rewrite Hram_pma in Hpma. injection Hpma as <-.
  assert (Hwrap : bv_unsigned pa + Z.of_nat len < bv_modulus 64).
  { change (bv_unsigned pa + Z.of_nat len < 18446744073709551616). lia. }
  destruct (scalar_ram_read_chunks_success 0x80000000 0x80000000 cs eff ram pa len
    pma_ram_attrs Hallow Hlo Hhi Hwrap) as (expected & Hexpected & _ & Hexpected_bus).
  destruct (scalar_read_chunks_success_ram_deterministic 0x80000000 0x80000000 []
    (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs)
    ram reads expected bytes (mem_read_bytes ram pa len) Hread Hexpected Hreads Hexpected_bus)
    as [_ Hbytes].
  exists pa, walk. exact (conj Htrans (conj Hwalk (conj Hallow (conj Hrange Hbytes)))).
Qed.
